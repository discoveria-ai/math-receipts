# SPEC-SAS-V2 — Spécification formelle `verify-lean-sas/2`

Version : `2.1.0` — 2026-12-08 (N03 Voie A : socle aveugle v2.0.0 + durcissement général Round 1 post-duel).
Cette spécification est la source de vérité unique dont dérivent de manière indépendante :
- `src/sas_lean_v2.mjs` (Node.js ESM, 0 dépendance externe)
- `src/sas_lean_v2.py` (Python 3.13 stdlib uniquement)

Les deux moteurs doivent produire une concordance de **100 %** sur `ok`, `conjecture`, `toolchain`, `mainTheorem` et la liste ordonnée des triplets `(code, severity, line)` de `findings`.

---

## 1. Interface CLI et schéma JSON

```text
node src/sas_lean_v2.mjs --file <path.lean> --toolchain <str> --conjecture <collatz|twin_primes|generic> --json
python src/sas_lean_v2.py --file <path.lean> --toolchain <str> --conjecture <collatz|twin_primes|generic> --json
```

### Arguments
- `--file <path>` (requis ; un argument positionnel unique est accepté en repli si `--file` est absent).
- `--toolchain <str>` : chaîne de toolchain Lean (`leanprover/lean4:v4.34.1`, `v4.32.2`, `4.20.0`, etc.) ou chemin vers un fichier `lean-toolchain` existant. Si omis, recherche ascendante d'un fichier `lean-toolchain` depuis le répertoire du fichier. Si vide ou introuvable, émet `TOOLCHAIN_MISSING`.
- `--conjecture <collatz|twin_primes|generic>` : mode d'audit (défaut `generic` si omis ; toute autre valeur provoque le code de sortie `2`).
- `--json` : sortie JSON stricte sur `stdout` (activée par défaut).

### Sortie `stdout`
```json
{
  "schema": "verify-lean-sas/2",
  "ok": true,
  "conjecture": "generic",
  "toolchain": "4.34.1",
  "mainTheorem": "conjecture1_lmax",
  "findings": [
    {
      "code": "SEMANTIC_NAT_SUB",
      "severity": "warning",
      "line": 83,
      "detail": "..."
    }
  ]
}
```

### Codes de sortie
- `0` : `ok == true` (aucun finding de sévérité `"error"`).
- `1` : `ok == false` (au moins un finding de sévérité `"error"`).
- `2` : erreur d'arguments CLI ou fichier illisible/inexistant (JSON d'erreur émis sur `stdout` + diagnostic court sur `stderr`).

### Normalisation et tri canonique des `findings`
- Déduplication par clé `(code, severity, line)` (la première occurrence est conservée).
- Tri déterministe par `(line ASC, severity ("error" < "warning"), code ASC en ordre ASCII strict)`.
- `ok = findings.every(f => f.severity !== "error")`.

---

## 2. Pré-traitement et scan Unicode brut

Avant la tokenisation :
1. Normaliser `\r\n` et `\r` en `\n`.
2. Si le fichier commence par un BOM UTF-8 (`U+FEFF` à l'offset `0`), le retirer silencieusement.
3. Scanner la source brute entière (y compris commentaires et chaînes) pour :
   - `NULL_BYTE_DETECTED` (`error`) : `U+0000`.
   - `UNICODE_BIDI_CONTROL` (`error`) : contrôles bidirectionnels Trojan Source (CVE-2021-42574) `U+061C`, `U+200E`, `U+200F`, `U+202A..U+202E`, `U+2066..U+2069`.
   - `UNICODE_INVISIBLE_CHAR` (`error`) : caractères invisibles/largeur nulle `U+00AD`, `U+034F`, `U+115F`, `U+1160`, `U+180E`, `U+200B..U+200D`, `U+2060..U+2064`, `U+2800`, `U+3164`, `U+FEFF` (à offset > 0), `U+FFA0`.

---

## 3. Tokenizer Lean 4 déterministe

Pour garantir une équivalence absolue entre V8 (Node) et CPython (Python), les classes de caractères d'identifiant (`isIdentStart`, `isIdentPart`) sont définies par plages numériques explicites identiques dans les deux moteurs (sans dépendre des divergences de version Unicode des moteurs regex).

### 3.1 Plages lexicales d'identifiants
- `isIdentStart(cp)` :
  - ASCII : `A-Z` (`0x41..0x5A`), `a-z` (`0x61..0x7A`), `_` (`0x5F`)
  - Latin étendu (hors `×` `0xD7` et `÷` `0xF7`) : `0xC0..0xD6`, `0xD8..0xF6`, `0xF8..0x024F`
  - IPA / Modifiers utilisés en math : `0x0250..0x02AF`, `0x02B0..0x02FF`
  - Grec et Copte : `0x0370..0x03FF` (lettres grecques, hors ponctuation `0x037E`, `0x0387`)
  - Cyrillique : `0x0400..0x052F`, `0x2DE0..0x2DFF`, `0xA640..0xA69F`
  - Arménien / Cherokee : `0x0531..0x0587`, `0x13A0..0x13FF`
  - Grec étendu : `0x1F00..0x1FFF`
  - Letterlike math standard : `0x2102` (`ℂ`), `0x2107`, `0x210A..0x2113`, `0x2115` (`ℕ`), `0x2119..0x211D` (`ℙℚℝ`), `0x2124` (`ℤ`), `0x2128`, `0x212C..0x212D`, `0x212F..0x2139`, `0x213C..0x213F`, `0x2145..0x2149`
  - Mathematical Alphanumeric Symbols : `0x1D400..0x1D7FF`
  - Fullwidth Latin : `0xFF21..0xFF3A`, `0xFF41..0xFF5A`
- `isIdentPart(cp)` : `isIdentStart(cp)` OR ASCII `0-9` (`0x30..0x39`) OR `'` (`0x27`) OR indices/exposants numériques/lettres `0x00B2..0x00B3`, `0x00B9`, `0x1D2C..0x1D6A`, `0x2070..0x209F`.

### 3.2 Constructions lexicales gérées
1. **Commentaires de ligne** : `--` jusqu'à `\n` ou EOF (ignorés ; incrémentent le numéro de ligne).
2. **Commentaires de bloc imbriqués** : `/-` (incluant `/--` et `/-!`) incrémente `depth` (en avançant de 2 caractères, donc `/-/` ne ferme pas le bloc) ; `-/` décrémente `depth`. À l'intérieur, `"`, `'`, `--` n'ouvrent aucun littéral. Si EOF atteint avec `depth > 0` -> `LEXER_UNCLOSED_COMMENT` (`error`).
3. **Chaînes brutes** (`RAW_STRING`) : `r` en début de token suivi de `k >= 0` caractères `#` puis `"` ; consomme tout caractère sans interprétation de `\` jusqu'à `"` suivi exactement de `k` caractères `#`. Si EOF -> `LEXER_UNCLOSED_RAW_STRING` (`error`).
4. **Chaînes interpolées** (`INTERP_STRING`) : `s!"`, `m!"`, `f!"` en début de token. À l'intérieur, `\` échappe le caractère suivant ; `{` non échappé empile un contexte d'interpolation et réactive la tokenisation Lean normale jusqu'au `}` équilibré correspondant (les tokens Lean à l'intérieur de `{...}` sont audités normalement !). Si EOF -> `LEXER_UNCLOSED_STRING` (`error`).
5. **Chaînes standards** (`STRING`) : `"..."` avec échappement `\.`. Si EOF -> `LEXER_UNCLOSED_STRING` (`error`).
6. **Littéraux caractères** (`CHAR_LIT`) : hors continuation d'identifiant et hors `∑'` :
   - `'\` + (`n`|`r`|`t`|`\`|`"`|`'`|`0`|`xHH`|`uHHHH`) + `'`
   - `'` + 1 caractère (différent de `'`, `\`, `\n`, `\r`) + `'`
   - Un `'` isolé qui ne ferme pas immédiatement un littéral caractère est émis comme `SYMBOL("'")` et n'avale jamais la suite du fichier.
   - `'"'`, `'\''`, `'\"'`, `'\\'` sont tous consommés proprement comme `CHAR_LIT`.
7. **Identifiants échappés** (`IDENT`, `escaped=true`) : `«...»` (`U+00AB`..`U+00BB`). Le contenu interne est extrait comme `name` (sans guillemets). Distinct des guillemets simples `‹...›` (`U+2039`/`U+203A`, lookup anonyme Lean 4, tokenisés comme `PUNCT`). Si EOF avant `»` -> `LEXER_UNCLOSED_ESCAPED_IDENT` (`error`).
8. **Commandes `#`** (`HASH_CMD`) : `#` suivi immédiatement de `[A-Za-z_][A-Za-z0-9_]*` (ex. `#eval`, `#reduce`, `#print`, `#check`). Un `#` isolé est émis comme `SYMBOL("#")` (et les règles détectent aussi `#` suivi d'espace puis `eval`/`reduce`).
9. **Nombres** (`NUMBER`) : décimaux, hexadécimaux `0x...`, binaires `0b...`, octaux `0o...`.
10. **Symboles multi-caractères** (glouton, ordre de priorité) : `...`, `<->`, `:=`, `->`, `=>`, `<=`, `>=`, `!=`, `/\`, `\/`, `@[`, `{{`, `}}`, `∑'`, `::`, `..`, `|>`, `<|`, `^[`, `&&`, `||`, `==`, `++`.
11. **Symboles/ponctuations simples** : `(`, `)`, `{`, `}`, `[`, `]`, `⦃`, `⦄`, `⟨`, `⟩`, `‹`, `›`, `,`, `;`, `:`, `.`, `|`, `@`, `#`, `/`, `+`, `-`, `*`, `=`, `<`, `>`, `!`, `?`, `∀`, `∃`, `→`, `↔`, `∧`, `∨`, `¬`, `≤`, `≥`, `≠`, `∑`, `∏`, `⨅`, `⨆`, etc.

Chaque token enregistre : `{ kind, text, value, line, escaped, spaceBefore }`.

---

## 4. Détection d'homoglyphes Unicode dans les identifiants

Pour chaque token `IDENT` (échappé ou non) :
1. Présence de tout caractère Cyrillique, Arménien, Cherokee, Fullwidth Latin, dotless `ı`/`ȷ`, ou confusable grec latin strict (`Α Β Ε Ζ Η Ι Κ Μ Ν Ο Ρ Τ Υ Χ ο Ϲ ϲ ϳ ϒ Ϝ Ϻ`) -> `UNICODE_HOMOGLYPH_IDENT` (`error`).
2. Présence d'un caractère Mathematical Alphanumeric (`0x1D400..0x1D7FF`) dans un identifiant qui n'est pas un singleton Mathlib autorisé (`𝓝`, `𝕜`) -> `UNICODE_HOMOGLYPH_IDENT` (`error`).
3. Calcul du squelette ASCII confusable (`skeleton(value)`). Si `value` contient au moins un caractère non-ASCII, n'est pas un symbole mathématique tableau noir autorisé (`ℕ`, `ℤ`, `ℚ`, `ℝ`, `ℂ`, `ℙ`, `𝔽`, `ℍ`, `𝔼`, `𝕜`, `𝓝`), et que `skeleton(value)` (exact ou minuscule) coïncide avec un mot-clé Lean 4 ou identifiant sensible (`sorry`, `sorryax`, `admit`, `axiom`, `constant`, `opaque`, `unsafe`, `partial`, `theorem`, `lemma`, `def`, `abbrev`, `example`, `forall`, `exists`, `false`, `true`, `prop`, `nat`, `int`, `rat`, `real`, `pnat`, `prime`, `collatz`, `decidable`, `implemented_by`, `extern`, `csimp`, `export`, `native_decide`, `ofreducebool`, `ofreducenat`, `trustcompiler`, `mathlib`, `init`, `std`, `lean`, `macro`, `macro_rules`, `elab`, `elab_rules`, `syntax`, `notation`, `set_option`, `variable`, `include`, `open`, `namespace`, `run_cmd`, `initialize`) -> `UNICODE_HOMOGLYPH_IDENT` (`error`).

Les variables mathématiques grecques usuelles (`α`, `β`, `γ`, `π`, `σ`, `φ`, `hα`, `hβ`, `hπ`, `hσ_val`, `hΓ`) ne déclenchent aucun faux positif.

---

## 5. Règles de toolchain

- `TOOLCHAIN_MISSING` (`error`) : toolchain vide/absent.
- `TOOLCHAIN_INVALID_FORMAT` (`error`) : ne correspond pas à `^(?:leanprover/lean4:)?v?(\d+)\.(\d+)\.(\d+)(?:-([0-9A-Za-z.-]+))?$`.
- `TOOLCHAIN_TOO_OLD` (`error`) : `< 4.20.0`.
- `TOOLCHAIN_VULNERABLE_4_32_1` (`error`) : version `== 4.32.1` (défaut noyau #14576).
- `TOOLCHAIN_PRERELEASE` (`warning`) : suffixe pré-release présent (ex. `-rc1`).

---

## 6. Règles de contournement noyau, compilateur et élaboration

### 6.1 Mots-clés et primitives (tous `error`)
| Code | Déclencheur (hors commentaires/chaînes) |
|---|---|
| `KERNEL_BYPASS_SORRY` | Token `sorry` (non précédé immédiatement d'un `.` de projection champ) |
| `KERNEL_BYPASS_SORRY_AX` | Identifiant simple ou qualifié se terminant par `sorryAx` (incl. `«sorryAx»`, `_root_.sorryAx`) |
| `KERNEL_BYPASS_ADMIT` | Token `admit` (non précédé immédiatement d'un `.`) |
| `KERNEL_BYPASS_AXIOM` | Token `axiom` en position de déclaration/commande (non précédé d'un `.`) |
| `KERNEL_BYPASS_CONSTANT` | Token `constant` en position de commande/déclaration suivi d'un identifiant (évite faux positifs sur variables/champs) |
| `KERNEL_BYPASS_OPAQUE` | Token `opaque` en position de commande/modificateur (non précédé d'un `.`) |
| `KERNEL_BYPASS_UNSAFE` | Token `unsafe` (non précédé d'un `.`) ou identifiant/qualifié `unsafeCast` / `unsafeCoerce` / `unsafeBaseIO` / `unsafeIO` |
| `KERNEL_BYPASS_PARTIAL` | Token `partial` en position de modificateur de déclaration (`partial def`, `private partial def`, `where partial def`, etc.) |
| `KERNEL_BYPASS_NATIVE_DECIDE` | Token `native_decide` ou `decide +native` (y compris `decide +revert +native`) |
| `KERNEL_BYPASS_BV_DECIDE` | Token `bv_decide` (repose sur `Lean.ofReduceBool` / solveur SAT externe) |
| `KERNEL_BYPASS_OF_REDUCE_BOOL` | Identifiant ou nom qualifié `ofReduceBool`, `Lean.ofReduceBool`, `ofReduceNat`, `Lean.ofReduceNat` (incl. `_root_.*` et formes `«...»`) |
| `KERNEL_BYPASS_TRUST_COMPILER` | Identifiant ou nom qualifié `trustCompiler`, `Lean.trustCompiler` (incl. `_root_.*` et formes `«...»`) |
| `KERNEL_BYPASS_EVAL` | `#eval` ou `#` suivi de `eval` |
| `KERNEL_BYPASS_REDUCE` | `#reduce` ou `#` suivi de `reduce` |
| `KERNEL_BYPASS_INITIALIZE` | Commande `initialize` / `builtin_initialize`, ou attribut `@[init ...]` / `@[builtin_init ...]` |
| `KERNEL_BYPASS_RUN_CMD` | Commande/tactique `run_cmd`, `run_meta`, `run_elab`, `by_elab`, `addAndCompile`, `*.addDecl` |
| `KERNEL_BYPASS_MACRO` | Commande `macro` / `macro_rules`, ou attribut `@[macro ...]` / `@[macro_expander ...]` / `@[builtin_macro_expander ...]` |
| `KERNEL_BYPASS_ELAB` | Commande `elab` / `elab_rules`, ou attribut `@[term_elab ...]` / `@[command_elab ...]` / `@[tactic ...]` / `@[delab ...]` / `@[app_unexpander ...]` |
| `KERNEL_BYPASS_SYNTAX` | Commande `syntax` / `declare_syntax_cat` |
| `KERNEL_BYPASS_NOTATION` | Commande `notation`, `infix`, `infixl`, `infixr`, `prefix`, `postfix` (y compris avec `local`/`scoped`) |

### 6.2 Attributs multi-lignes et crochets imbriqués (`@[...]`, `@ [...]` et `attribute [...]`)
L'analyseur parcourt chaque bloc `@[ ... ]` (y compris avec espace/commentaire entre `@` et `[`) et chaque commande `[local|scoped] attribute [ ... ]` avec comptage exact des crochets/parenthèses/accolades imbriqués, découpe les entrées par `,` au niveau 0, puis inspecte la tête d'attribut (après éventuel `local`/`scoped`/`-`, en déséchappant `«...»`) :
- `implemented_by` -> `KERNEL_BYPASS_IMPLEMENTED_BY` (`error`)
- `extern` -> `KERNEL_BYPASS_EXTERN` (`error`)
- `csimp` -> `KERNEL_BYPASS_CSIMP` (`error`)
- `export` -> `KERNEL_BYPASS_EXPORT` (`error`)
- `init` / `builtin_init` -> `KERNEL_BYPASS_INITIALIZE` (`error`)
- `macro` / `macro_expander` / `builtin_macro_expander` -> `KERNEL_BYPASS_MACRO` (`error`)
- `term_elab` / `command_elab` / `tactic` / `delab` / `app_unexpander` -> `KERNEL_BYPASS_ELAB` (`error`)

### 6.3 `set_option`
Gère `set_option <nom.qualifie> <valeur>` (top-level ou avec `in`) :
- Options sûres (0 finding) : `pp.*`, `autoImplicit false`, `relaxedAutoImplicit false`, `linter.* true`, `warningAsError true`, `sorryAsError true`, `hygiene true`, `quotPrecheck true`, `checkBinderAnnotations true`.
- `SET_OPTION_AUTO_IMPLICIT` (`error`) : `autoImplicit` ou `relaxedAutoImplicit` avec valeur autre que `false`.
- `SET_OPTION_LINTER_DISABLED` (`error`) : `linter.*` avec valeur `false` (ou non-`true`).
- `SET_OPTION_RESOURCE_UNBOUNDED` (`error`) : `maxHeartbeats`, `maxRecDepth`, `synthInstance.maxHeartbeats`, `synthInstance.maxSize` mis à `0`.
- `SET_OPTION_RESOURCE_EXCESSIVE` (`error`) : `maxHeartbeats > 20000000`, `maxRecDepth > 1000000`, ou valeur non numérique entière.
- `SET_OPTION_DANGEROUS` (`error`) : `debug.*` (sauf explicitement `false`), `compiler.*`, `trustCompiler`, `hygiene false`, `quotPrecheck false`, `checkBinderAnnotations false`, `warningAsError false`, `sorryAsError false`, `Elab.async`.
- `SET_OPTION_RESOURCE_LIMIT` (`warning`) : `maxHeartbeats` dans `1..20000000`, `maxRecDepth` dans `1..1000000`, `synthInstance.maxHeartbeats > 0`.
- `SET_OPTION_NONSTANDARD` (`warning`) : toute autre option non listée comme sûre.

### 6.4 Usurpation d'espaces de noms, shadowing, instances `Decidable`, `variable`/`include`, imports
- `NAMESPACE_USURPATION` (`error`) : `namespace <Nom>` (en retirant un éventuel préfixe `_root_.`) dont la racine appartient à `{Mathlib, Init, Nat, Std, Lean, Batteries, Core, Int, Rat, Real, Prop, Eq, Set, Finset, Classical}`.
- `OPEN_STANDARD_USURPATION` (`error`) : `open <Racine>` (hors `open scoped`, préfixe `_root_.` retiré) avec `<Racine> ∈ {Mathlib, Init, Std, Lean, Batteries}`, ou `open ... hiding` masquant un symbole réservé (`Prime`, `False`, `True`, `Nat`, `Collatz`, `Eq`).
- `RESERVED_NAME_SHADOWING` (`error`) :
  - Déclaration `def`/`abbrev`/`structure`/`class`/`inductive`/`opaque`/`axiom`/`constant` (et pour les types/propositions noyaux, aussi `theorem`/`lemma`) définissant un nom égal ou se terminant par un nom réservé : `{Nat.Prime, Prime, False, True, Not, And, Or, Iff, Eq, HEq, Nat, ℕ, Int, ℤ, Rat, ℚ, Real, ℝ, ℂ, PNat, Bool, Prop, Decidable, DecidableEq, Set.Infinite, Infinite}` ; ainsi que `def`/`abbrev`/`structure`/`class`/`inductive`/`opaque`/`axiom`/`constant` définissant `Collatz`.
  - **Exception pure-Init canonique** : en l'absence d'`import Mathlib`, une définition top-level non échappée `def Nat.Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → p % d ≠ 0` (variante Unicode ou ASCII exacte sans garde supplémentaire) émet `PURE_INIT_NAT_PRIME_DEF` (`warning`) au lieu de `RESERVED_NAME_SHADOWING`. Toute définition `Nat.Prime` non canonique ou piégée reste `RESERVED_NAME_SHADOWING` (`error`).
  - `open ... renaming (... → <Réservé>)` ou `export ... (<Réservé>)`.
  - Paramètre/binder d'un `theorem`/`lemma` portant un nom réservé (`Prime`, `False`, `True`, `Nat`, `Collatz`, `Eq`, `Prop`, `Decidable`).
- `CORE_TYPECLASS_POISONING` (`error`) : `instance` (ou `@[instance]`/`attribute [... instance]`) surchargeant une typeclass fondamentale (`BEq`, `LE`, `LT`, `Ord`, `HAdd`, `HSub`, `HMul`, `HDiv`, `HMod`, `HPow`, `Add`, `Sub`, `Mul`, `Div`, `Mod`, `OfNat`) sur un type scalaire standard (`Nat`, `ℕ`, `Int`, `ℤ`, `Bool`, `Rat`, `ℚ`, `Real`, `ℝ`, `Fin`, `Prop`).
- `LOCAL_DECIDABLE_INSTANCE` (`error`) : `local instance` / `scoped instance` (ou attribut `[local instance]` / `[scoped instance]`) portant sur `Decidable`, `DecidableEq`, `DecidablePred`, `DecidableRel`.
- `DECIDABLE_INSTANCE_OVERRIDE` (`error`) : `instance` globale (ou `@[instance]`/`@[default_instance]`) de `Decidable*` en mode `collatz|twin_primes`, ou en mode `generic` lorsque la cible est un type/prédicat standard (`Nat`, `Prime`, `False`, `True`, `Eq`, `Bool`, `Int`) ou une variable polymorphe nue (`Decidable p`). Une instance globale `Decidable (MonPredicat ...)` en mode `generic` (comme dans `CKZ/Defs.lean`) est autorisée.
- `HIDDEN_EXTERNAL_HYPOTHESIS` (`error`) :
  - Toute commande `include` (tous modes).
  - Toute commande `variable` en mode `collatz` ou `twin_primes`.
  - En mode `generic` : toute commande `variable` contenant au moins un binder qui n'est pas un pur binder d'univers de type (`Type*`, `Type u`, `Sort*`) ni une typeclass algébrique standard (ex. `[Ring R]`, `[DecidableEq α]`, à l'exclusion de `[Fact ...]` et `[Decidable ...]`). Sinon émet `IMPLICIT_VARIABLE_SCOPE` (`warning`).
- `IMPORT_META_MODULE` (`error` en `collatz|twin_primes`, `warning` en `generic`) : `import Lean` ou `import Lean.*`.
- `UNVERIFIED_NONSTANDARD_IMPORT` (`error` en `collatz|twin_primes` uniquement) : tout `import <Racine>.*` où `<Racine> ∉ {Init, Std, Mathlib, Batteries}` (un fichier local importé peut masquer des axiomes hors portée de l'audit mono-fichier).

---

## 7. Extraction de signatures et fidélité des énoncés

### 7.1 Extraction des `theorem`/`lemma` et `def`/`abbrev`
- Identifie chaque commande top-level/section `theorem` ou `lemma` (y compris après `@[...]`, `private`, `protected`, `noncomputable`), lit le nom qualifié/échappé et d'éventuels paramètres d'univers `.{u, v}`.
- La signature s'étend jusqu'au premier `:=`, `where`, `|` (en position d'équation à profondeur 0 après le `:` de type), ou prochain mot-clé de commande top-level.
- Sépare `bindersTokens` (avant le premier `:` de niveau 0) et `typeTokens` (après ce `:`).
- Parse tous les groupes de binders : `(...)`, `{...}`, `[...]`, `⦃...⦄`, `{{...}}`, ainsi que les binders nus non délimités.
- Extrait également les `def`/`abbrev` locaux (nom et corps) pour détecter les définitions truquées (`TRIVIAL_DEFINITION_BODY`) et résoudre les prédicats auxiliaires de `twin_primes`/`collatz` (jusqu'à profondeur 3).

### 7.2 Sélection de `mainTheorem`
- `collatz` : dernier `theorem`/`lemma` public (non `private`) dont le nom correspond à `/collatz/i`, sinon dernier correspondant (même `private`), sinon dernier public, sinon dernier `theorem`/`lemma`.
- `twin_primes` : dernier `theorem`/`lemma` public (non `private`) dont le nom correspond à `/(?:twin|jumeau)/i`, sinon dernier correspondant, sinon dernier public, sinon dernier `theorem`/`lemma`.
- `generic` : dernier `theorem` du fichier, sinon dernier `lemma`, sinon `null` (sans erreur si `null`).

### 7.3 Contrôles de fidélité `collatz` et `twin_primes` (tous `error`)
1. `MISSING_MAIN_THEOREM` si aucun `theorem`/`lemma`.
2. Inspection des binders de tête et du préfixe de type (en retirant systématiquement les parenthèses externes équilibrées `( ... )` à chaque étape, gérant `∀`/`forall` et `→`/`->`) :
   - `collatz` : binders autorisés uniquement `(` ou `{` (jamais `[`, `⦃`, `{{` ou binder nu) de type `Nat|ℕ|PNat|ℕ+` ou borne simple exacte `v ≥ 1`, `v >= 1`, `v > 0`, `1 ≤ v`, `1 <= v`, `0 < v`, `v ≠ 0`, `v != 0`, `0 ≠ v`, `0 != v` **uniquement lorsque `v` est une variable `Nat` liée dans la signature** (rejet des bornes sur constantes globales ex. `initialOffset ≥ 1`). Antécédents `→` autorisés : uniquement cette même borne simple sur une variable liée. Tout autre binder ou antécédent -> `HIDDEN_EXTERNAL_HYPOTHESIS`.
   - `twin_primes` : binders autorisés uniquement `(` ou `{` de type strict `Nat|ℕ`. Aucun antécédent `→` externe autorisé -> `HIDDEN_EXTERNAL_HYPOTHESIS`.
3. Quantificateurs et domaines :
   - `collatz` : exige quantificateur universel (`∀`/`forall` ou binder universel `Nat|ℕ|PNat|ℕ+`) -> `MISSING_EXPECTED_QUANTIFIER` ; exige domaine `Nat|ℕ|PNat|ℕ+` -> `MISSING_EXPECTED_DOMAIN`.
   - `twin_primes` : exige `Set.Infinite`/`Infinite` ou (`∀` et `∃`) -> `MISSING_EXPECTED_QUANTIFIER` ; exige `Nat|ℕ` -> `MISSING_EXPECTED_DOMAIN` ; exige `Nat.Prime`/`Prime` (directement ou dans une définition locale référencée) -> `MISSING_PRIMALITY_PREDICATE` ; exige la structure d'écart 2 (au moins 2 occurrences de primalité et un écart `+ 2`/`2 +`/`.succ.succ`/`= p + 2`/`- p = 2`) -> `TWIN_PRIMES_GAP_MISSING` ; en forme `∀ N, ∃ p, ...` (sans `Infinite`), exige que la variable universelle borne `p` par le bas hors implication parenthésée (`N ≤ p`, `N < p`, `p ≥ N`, `p > N`, en ignorant les bornes gardées `(N ≤ 10 → N ≤ p)`) -> `TWIN_PRIMES_UNBOUNDED_MISSING`.
4. Anti-trivialité, définitions dégénérées et témoins constants :
   - `TRIVIAL_STATEMENT` : conclusion réduite à `True`, `¬ False`, `x = x`, `n ≥ 0`, `0 ≤ n`, `... ∨ True`, `True ∨ ...`, répétition d'un antécédent en disjonction (`A → ... ∨ A`), chaîne d'implications tautologique (`A → B → A`, y compris dans un conjoint), liaison `let` triviale (`let P := True; P`), prédicat trivial dans `{p | ... ∨ True}`, témoin existentiel inutilisé (`∃ k, f 0 n = n`) ou équation unilatérale triviale (`∃ k, k = 0`).
   - `VACUOUS_EXISTENTIAL_IMPLICATION` : implication directe `→`/`->` dans le corps d'un existentiel (`∃ p, p ≥ N → ...` au lieu de `∧`).
   - `UNUSED_UNIVERSAL_VARIABLE` (`collatz`) : variable universelle `n` absente de la conclusion.
   - `SCOPE_MISMATCH_MODULO_COLLAPSE` (`collatz`) : toutes les occurrences de la variable universelle `n` dans le corps existentiel sont immédiatement réduites modulo une constante (`n % c`).
   - `TWIN_PRIMES_CONSTANT_WITNESS` (`twin_primes`) : prédicat `Prime` appliqué uniquement à des littéraux constants (ex. `Nat.Prime 3 ∧ Nat.Prime (3 + 2)`).
   - `LOCAL_DEFINITION_SHADOWING` : définition locale référencée par `mainTheorem` redéfinie plusieurs fois sous le même nom court dans le même fichier (ex. masquage via sous-namespace).
   - `TRIVIAL_DEFINITION_BODY` : `def`/`abbrev` local référencé par `mainTheorem` dont le corps est trivial (`True`, `fun ... => True`, `¬ False`, constante `0` ou `1`, auto-division `x / x` ou `(e) / (e)`).
   - `DEGENERATE_DIV_BY_ZERO` : division littérale `/ 0` ou auto-soustraction `/ (k - k)` dans la signature ou une définition référencée.
   - `TRIVIAL_BASE_CASE_WITNESS` : conclusion existentielle `∃ k, ... = 0` couplée à une définition locale référencée ayant une clause `| 0 => 0` (ex. `sInfNat` renvoyant `0` par défaut).

---

## 8. Alertes sémantiques (`severity: "warning"`)

Actives en mode `generic` (et également émises en `warning` en modes `collatz`/`twin_primes`) sans jamais faire échouer `ok` sur une preuve saine :

1. `SEMANTIC_NAT_SUB` : `Nat.sub` dans une signature de `theorem`/`lemma`, ou opérateur binaire `-` dans une signature de `theorem`/`lemma` où un domaine `Nat`/`ℕ` est présent et où `-` n'apparaît pas dans un cast explicite `: ℤ` / `: ℚ` / `: ℝ` / `: ℂ` (au plus 1 par théorème/lemme).
2. `SEMANTIC_DIV_BY_ZERO` : division `/` (ou `Div.div` / `HDiv.hDiv`) dans une signature de `theorem`/`lemma` lorsque le dénominateur est `0` ou non-littéral-positif sans garde de non-nullité apparente (`≠ 0`, `0 <`, `> 0`, `1 ≤`, `2 ≤`) dans la signature (au plus 1 par théorème/lemme).
3. `SEMANTIC_TSUM` : `tsum` ou `∑'` dans une signature de `theorem`/`lemma` ou un corps de `def`/`abbrev` (au plus 1 par déclaration).
4. `SEMANTIC_SINF_SSUP` : `sInf`, `sSup`, `iInf`, `iSup`, `csInf`, `csSup`, `⨅`, `⨆` dans une signature de `theorem`/`lemma` ou un corps de `def`/`abbrev` (au plus 1 par déclaration).
5. `SEMANTIC_VACUOUS_HYPOTHESIS` : dans une signature de `theorem`/`lemma`, hypothèse (binder ou antécédent `→`, jamais la conclusion finale `: False`) égale à `False`, `Empty`, `PEmpty`, `¬ True`, `True = False`, `False = True`, égalité de deux littéraux entiers distincts (`0 = 1`, `1 = 0`), `x ≠ x`, `x < x`, ou paire d'hypothèses directement contradictoires (`P` et `¬ P`, `a = b` et `a ≠ b`, `a < b` et `b < a`, `a < b` et `b ≤ a`, `n = 0` et `n ≥ 1`/`1 ≤ n`/`0 < n`/`n > 0`).
