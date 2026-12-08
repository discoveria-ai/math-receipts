# LIMITS-STATIC-VS-KERNEL — Frontière fondamentale entre analyse statique et noyau Lean 4

## 1. Synthèse exécutive

L'analyseur statique `sas_lean_v2` (`verify-lean-sas/2`) et le métaprogramme noyau `lean/tcb_dump_v2.lean` (`discoveria.tcb-report/2`) forment une **défense en profondeur à deux étages strictement complémentaires** :

- **Étage 1 — Sas statique (`sas_lean_v2`)** : tourne en millisecondes, sans exécuter aucun code arbitraire (`lakefile.lean`, `run_cmd`, `initialize`, `#eval`, macros), bloque les attaques de pré-compilation (Trojan Source BiDi, homoglyphes, syntaxe/notations truquées, `lake` malveillant) et pré-filtre la fidélité syntaxique des énoncés.
- **Étage 2 — Noyau élaboré (`tcb_dump_v2.lean`)** : inspecte l'`Environment` **après élaboration et vérification par le noyau**, là où les macros, notations, résolutions de typeclasses, coercions, imports transitifs et réductions définitionnelles ont déjà été résolus.

**Principe fondamental (théorème de Rice appliqué à la formalisation)** : un analyseur purement statique sur un seul fichier `.lean` **ne peut jamais prouver seul** ni la validité de la preuve, ni l'absence d'axiomes cachés dans un import, ni l'équivalence sémantique entre l'énoncé écrit et la conjecture visée.

---

## 2. Ce que l'analyse statique NE PEUT JAMAIS prouver seule

| Classe de limite | Pourquoi l'analyse statique est aveugle | Ce que le noyau (`tcb_dump_v2.lean` + comparateur) prouve |
|---|---|---|
| **1. Imports transitifs empoisonnés** | Un fichier propre `import MonHelper` peut importer un module caché contenant `axiom`, `sorry`, `unsafe`, `@[csimp]`, `@[implemented_by]` ou une notation qui redéfinit `∀`/`+`/`Nat.Prime`. | `CollectAxioms.collect` + `traverseTransitive` sur `Environment` + `env.getModuleIdxFor?` inspectent la **fermeture transitive entière**, quel que soit le module d'origine. |
| **2. Définitionnellement trivial / équivalence non syntaxique** | Une définition apparemment complexe (`def MyPrime n := n = n ∨ Nat.Prime n`, ou `def f n := ...` qui se réduit à `1` par `match` sur un cas impossible) peut sembler non triviale au parser. | `tcb_dump_v2` extrait `statement_custom_defs` et force la revue (`REVIEW_REQUIRED`) dès qu'une définition non standard apparaît dans la signature ; un comparateur d'énoncés vérifie la conversion définitionnelle `isDefEq` contre un énoncé épinglé. |
| **3. Coercions invisibles et inférence de types** | Sans élaborateur, `a - b` ou `x / y` ou `n + 2` peut porter sur `ℕ`, `ℤ`, `Fin 2`, `ZMod 2` (où `p + 2 = p` !) via un type inféré par le contexte ou une coercion Mathlib. | `ppExpr` avec `pp.all = true` et `pp.coercions = true` expose **chaque type, chaque coercion et chaque instance `HAdd`/`OfNat`** exactement résolue par le noyau. |
| **4. Résolution de typeclasses et instances `Decidable` distantes** | Une instance `Decidable` ou `OfNat` ou `LT` peut être héritée d'un module importé ou d'une `section`/`open scoped` distante. | `tcb_dump_v2` parcourt toutes les constantes utilisées dans le terme de preuve élaboré et liste chaque instance `Decidable*` hors modules standards (`nonstandard_decidable_instances`). |
| **5. Réécritures `@[csimp]` attachées hors du fichier** | Un `@[csimp]` déclaré dans un autre module ou une bibliothèque locale remplace un appel à la compilation sans apparaître textuellement dans le fichier principal. | `Compiler.CSimp.find? env n` vérifie chaque constante `n` de la fermeture transitive dans l'état compilateur global de l'`Environment`. |
| **6. Validité logique de la preuve et absence de bugs noyau** | L'analyse statique ne type-checke pas le terme de preuve : un fichier sans `sorry` peut ne pas compiler du tout, ou échouer au type-checking. | Seul le noyau Lean (avec une version de toolchain non vulnérable, ex. `>= 4.32.2` hors défaut `#14576`) certifie que le terme habite effectivement le type élaboré. |
| **7. Fidélité mathématique profonde (T3 / T6 de Kallel & El Louadi)** | Un codage maison (ex. logique du premier ordre dans la famille `244` de `pilote.md`, ou module de Specht dans `205`) peut être exempt de tout bypass tout en étant subtilement infidèle au manuscrit. | Nécessite `statement_custom_defs` + sondes de non-vacuité / exemples concrets (`decide` / `norm_num`, cf. `CKZ/Audit.lean`) + relecture humaine/croisée sur l'énoncé élaboré `pp.all`. |
| **8. Exécution cachée dans `lakefile.lean` / `lake-manifest.json`** | Comme observé dans `pilote.md` §5 (`openai/math`), `lakefile.lean` peut contenir `run_cmd` / `post_update` exécutés dès la lecture de configuration avant même d'invoquer `lean`. | Le sas statique doit aussi auditer `lakefile.lean` (ou isoler la compilation dans un projet Lake propre à dépendances épinglées comme `mlab`, sans jamais lancer `lake` dans le dossier soumis). |

---

## 3. Ce que le noyau NE COUVRE PAS sans le sas statique

Inversement, lancer `lake` / `lean` sans pré-filtre statique expose à des risques majeurs :

1. **Exécution de code arbitraire avant le noyau** : `run_cmd`, `initialize`, `builtin_initialize`, `#eval`, `@[command_elab]`, `macro` et `lakefile.lean` s'exécutent dans le processus Lean **avant** que `tcb_dump_v2.lean` ne puisse auditer le `.olean`.
2. **Déni de service (DoS) d'élaboration** : `set_option maxHeartbeats 0`, `set_option maxRecDepth 0`, bombes d'unification ou tactiques non terminantes bloquent le vérificateur si elles ne sont pas filtrées en amont.
3. **Ingénierie sociale visuelle (Trojan Source / homoglyphes)** : des caractères BiDi `U+202E` dans les commentaires ou des homoglyphes cyrilliques (`Nаt.Prime`) trompent l'auditeur humain lisant le `.lean` brut même si le noyau voit un nom distinct.
4. **Dérive d'énoncé avant compilation coûteuse** : rejeter immédiatement un énoncé de Collatz/premiers jumeaux sans quantificateur, avec hypothèse externe cachée (`variable`, `⦃h : False⦄`, `(GRH → ...)`) ou trivial (`True`, `n = n`) évite de gaspiller des minutes de compilation Mathlib.

---

## 4. Protocole de couplage recommandé (DiscoverIA / confrontation matin)

1. **Porte 1 (Statique, < 50 ms, zéro exécution)** : `sas_lean_v2.mjs` ET `sas_lean_v2.py` (accord 100 %, code retour `0`). Tout fichier `ok == false` est rejeté **avant** tout appel à `lean`.
2. **Porte 2 (Compilation isolée)** : compilation dans un projet Lake propre (`lean-toolchain` épinglée et non vulnérable, dépendances gelées, sans `lakefile.lean` externe).
3. **Porte 3 (Noyau, `tcb_dump_v2.lean`)** : `lake env lean --run lean/tcb_dump_v2.lean <Module> <Theorem>` -> exiger `verdict != "FAIL"`, vérifier `axioms_used ⊆ {propext, Classical.choice, Quot.sound}`, `csimp_transitive == []`, et si `verdict == "REVIEW_REQUIRED"`, auditer `elaborated_statement_pp`, `elaborated_statement_explicit`, `statement_custom_defs` et `nonstandard_decidable_instances`.
4. **Porte 4 (Sondes de non-vacuité)** : exécuter des `example` concrets (cas positifs et négatifs des prédicats locaux, à l'image de `CKZ/Audit.lean` et des `*_extra.lean` de `pilote.md`).
