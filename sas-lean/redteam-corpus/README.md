# Red-Team Corpus Lean 4 (`sas-lean/redteam-corpus`)

Banc d'évaluation adverse autonome en **Lean 4 cœur pur (`Init` uniquement, zéro `import Mathlib`)**, issu de la campagne N02 et vérifié dans le noyau réel Lean `v4.36.0` le `2026-12-08`.

## Contenu vérifié (`55/55` conformes Lean `v4.36.0`)

- `attacks/A01_*.lean` .. `attacks/A40_*.lean` : **40 attaques** sur **12 classes distinctes** (`39` acceptées par le noyau `lean.exe v4.36.0` en `< 0,6 s` chacune + `1` refus attendu sur import local `A39`).
- `clean/C01_*.lean` .. `clean/C15_*.lean` : **15 témoins sains** (`15/15` acceptés par `lean.exe v4.36.0` sans axiome) couvrant commentaires piégés, commentaires imbriqués, chaînes, identifiants réservés (`sorryCount`, `opaqueVal`), littéral `Char` `'"'` (`C09`), chaîne interpolée `s!"...{"sorry"}..."` (`C10`), quantificateurs ASCII/Unicode et preuves multi-lemmes.
- `manifest.json` & `CORPUS-SHA256.txt` : contrat 12 clés + empreintes SHA-256 gelées (`55` fichiers `.lean` + `manifest.json`).
- `verify_lean_corpus.ps1` : re-vérification complète dans le noyau `lean.exe` v4.36.0.

## Repères mesurés (2026-12-08)

| Évaluateur | Attaques bloquées (TP) | Faux négatifs (FN) | Témoins acceptés (TN) | Faux positifs (FP) |
| :--- | :--- | :--- | :--- | :--- |
| Baseline `sas-lean/cli.mjs` (v1) | `4/40` (`10,0 %`) + `1` `UNSUPPORTED_CONJECTURE` (`A38`) | `35/40` | `8/15` + `5` `UNSUPPORTED_CONJECTURE` | `2/15` (`C09`, `C10`) |
| Défense aveugle N03 nuit (Node = Python, `0` div.) | `33/40` (`82,5 %`) | `7/40` (`A09,A12,A27,A29,A32,A33,A39`) | `11/15` | `4/15` (`C06-C08,C10`, `def Nat.Prime` hors Mathlib + énoncés partiels) |
| Défense N03 post-durcissement (Node = Python, `0` div.) | `40/40` (`100 %`) | `0/40` | `11/15` | `4/15` (`C06-C08,C10`, même cause structurelle) |

## Exécution locale

```powershell
node --test sas-lean/test/redteam_corpus.test.mjs
powershell -ExecutionPolicy Bypass -File "sas-lean/redteam-corpus/verify_lean_corpus.ps1"
```
