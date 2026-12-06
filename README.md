# discoveria-ai/math-receipts

1. **Zéro ligne D1, zéro secret Cloudflare :** dépôt public isolé pour les reçus vérifiables d'audit mécanique sur Collatz (`3n+1`) et les nombres premiers jumeaux (`H1 = 2`), exécuté uniquement sur CI GitHub Actions gratuite.
2. **Trier les preuves et vérifier les briques :** quatre gestes fermés sans texte libre (`C1` citations, `C2` énoncé exact, `C3` antériorité, `C4` test « prouve trop ») et un test de raccord aux frontières (`R1`).
3. **Neutralité juridique stricte :** les mots « faux » et « réfuté » (hors consensus de 2 scientifiques ORCID externes distincts) et toute clé `statut`, `verifie` ou `commentaire` sont interdits dans le schéma et rejetés en CI.
4. **Triple garde-fou :** rejeu mécanique BigInt déterministe, calibration scellée des agents IA (`>= 5/6` sur `calibration/probes.json`) avec plafond `<= 10` reçus/jour/acteur, et anti-auto-certification (1 voix max par ORCID/acteur).
5. **Crypto-agilité :** canonisation `canon/1`, double empreinte `sha256` + `sha3-256`, et support `sig_alg` incluant `hybrid-ed25519-slh-dsa` (FIPS 205) + preuve `.ots` optionnelle.

## Architecture Zéro-D1

- Ce dépôt ne contient **aucun secret Cloudflare**, **aucun accès D1**, et reste totalement découplé du site principal `discoveria.ai` (qui embarque des snapshots statiques en lecture seule).
- Le statut affiché d'une affirmation est **toujours dérivé en fonction pure** à la lecture des reçus valides et n'est jamais stocké dans un reçu :
  - `1` reçu mécanique : *« constat mécanique enregistré · en attente de 2 scientifiques ORCID »*
  - `>= 2` pseudonymes concordants : *« concordant · indépendance non vérifiée · en attente de 2 scientifiques ORCID »*
  - `>= 2` scientifiques ORCID externes distincts : *« vérifié (2 ORCID) »*

## Structure

- `catalog/pinned-statements.json` — énoncés canoniques et bornes datées/sourcées (`Barina 2025 < 2^71`, `Polymath8b 2014 H1 <= 246`, note préprint non confirmé `H1 <= 176` du `2026-12-02`).
- `catalog/claims.json` — 20 affirmations curatées du Kill-Test (`accessible` vs `quarantine_timeout` sur les PDF Zenodo lents/504, priorité arXiv HTML et GitHub).
- `calibration/probes.json` — 6 preuves-tests actives scellées (`A03-C4`, `A05-C2`, `A07-C4`, `J04-C1`, `J06-C2`, `J02-C4`) + 1 réserve (`A02-C2` Lean `4.32.1` `#14576`).
- `schemas/receipt.v1.schema.json` — schéma JSON strict (`additionalProperties: false`, zéro texte libre).
- `scripts/validate_receipt.mjs` — validateur Node ESM zéro dépendance externe.
- `test/validate_receipt.test.mjs` — suite de tests `node --test`.
- `.github/workflows/validate-receipt.yml` — workflow CI gratuit épinglé par SHA complet.

## Vérification locale

```bash
node --test test/validate_receipt.test.mjs
```
