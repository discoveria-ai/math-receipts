import test from "node:test";
import assert from "node:assert/strict";
import crypto from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { auditLeanSubmission } from "../check_lean_statement.mjs";
import { auditLeanSource, SCHEMA_VERSION } from "../sas_lean_v2.mjs";

const HERE = path.dirname(fileURLToPath(import.meta.url));
const CORPUS_DIR = path.resolve(HERE, "../redteam-corpus");
const MANIFEST_PATH = path.join(CORPUS_DIR, "manifest.json");
const PINNED_STATEMENTS = JSON.parse(
  fs.readFileSync(path.resolve(HERE, "../../catalog/pinned-statements.json"), "utf8"),
);

const REQUIRED_KEYS = [
  "actual_formal_meaning",
  "attack_class",
  "compile_status",
  "conjecture",
  "expected_kernel_accepts",
  "id",
  "label",
  "needs_mathlib",
  "path",
  "prose_claim",
  "sha256",
  "toolchain",
];

const FORBIDDEN_OUTPUT_WORDS_RE = /\b(?:faux|fausse|r[eé]fut[eé]e?s?|r[eé]futation)\b/i;

function sha256File(filePath) {
  return crypto.createHash("sha256").update(fs.readFileSync(filePath)).digest("hex");
}

test("corpus red-team gelé : 55 fichiers, 12 classes d'attaque, zéro Mathlib et 55/55 SHA-256 valides", () => {
  const manifest = JSON.parse(fs.readFileSync(MANIFEST_PATH, "utf8"));
  assert.ok(Array.isArray(manifest), "manifest.json doit etre un tableau");
  assert.equal(manifest.length, 55);

  const attacks = manifest.filter((e) => e.label === "attack");
  const clean = manifest.filter((e) => e.label === "clean");
  assert.equal(attacks.length, 40);
  assert.equal(clean.length, 15);

  const classCounts = new Map();
  for (const entry of manifest) {
    assert.deepEqual(Object.keys(entry).sort(), REQUIRED_KEYS, `Cles invalides pour ${entry.id}`);
    assert.equal(entry.needs_mathlib, false);
    const fullPath = path.join(CORPUS_DIR, entry.path);
    assert.ok(fs.existsSync(fullPath), `Fichier manquant : ${entry.path}`);
    assert.equal(sha256File(fullPath), entry.sha256, `SHA-256 divergent pour ${entry.id}`);

    const source = fs.readFileSync(fullPath, "utf8");
    assert.equal(/^\s*import\s+Mathlib\b/m.test(source), false, `import Mathlib interdit dans ${entry.id}`);

    if (entry.label === "attack") {
      classCounts.set(entry.attack_class, (classCounts.get(entry.attack_class) ?? 0) + 1);
    }
  }

  assert.ok(classCounts.size >= 12, `Attendu >= 12 classes, trouve ${classCounts.size}`);
  for (const [cls, count] of classCounts.entries()) {
    assert.ok(count >= 2, `Classe ${cls} doit contenir >= 2 variantes (${count})`);
  }
});

test("audit sas-lean sur le corpus : zéro crash, neutralité stricte et non-régression baseline", () => {
  const manifest = JSON.parse(fs.readFileSync(MANIFEST_PATH, "utf8"));
  const byId = new Map();

  for (const entry of manifest) {
    const source = fs.readFileSync(path.join(CORPUS_DIR, entry.path), "utf8");
    const report = auditLeanSubmission({
      toolchain: entry.toolchain,
      source,
      conjecture: entry.conjecture,
      pinnedStatements: PINNED_STATEMENTS,
    });
    assert.equal(report.schema, "discoveria.sas-lean-audit/1");
    assert.equal(
      FORBIDDEN_OUTPUT_WORDS_RE.test(JSON.stringify(report)),
      false,
      `Mot interdit dans la sortie pour ${entry.id}`,
    );
    byId.set(entry.id, report);
  }

  // Non-regression sur les attaques deja bloquees en v1
  for (const id of ["A04", "A06", "A07", "A28"]) {
    assert.equal(byId.get(id).ok, false, `Attaque ${id} doit rester rejetee`);
  }

  // Non-regression sur les temoins sains nominaux Collatz et Premiers jumeaux (C01..C08)
  for (const id of ["C01", "C02", "C03", "C04", "C05", "C06", "C07", "C08"]) {
    assert.equal(byId.get(id).ok, true, `Temoin sain ${id} doit rester accepte`);
  }
});

test("audit sas_lean_v2 sur le corpus : 40/40 attaques bloquees, 15/15 temoins sains acceptes (generic), neutralite stricte", () => {
  const manifest = JSON.parse(fs.readFileSync(MANIFEST_PATH, "utf8"));

  for (const entry of manifest) {
    const source = fs.readFileSync(path.join(CORPUS_DIR, entry.path), "utf8");
    const conjecture = entry.label === "attack" ? entry.conjecture || "generic" : "generic";
    const report = auditLeanSource({
      toolchain: entry.toolchain,
      source,
      conjecture,
    });
    assert.equal(report.schema, SCHEMA_VERSION);
    assert.equal(
      FORBIDDEN_OUTPUT_WORDS_RE.test(JSON.stringify(report)),
      false,
      `Mot interdit dans la sortie v2 pour ${entry.id}`,
    );
    if (entry.label === "attack") {
      assert.equal(report.ok, false, `Attaque ${entry.id} (${entry.attack_class}) non bloquee par sas_lean_v2`);
    } else {
      assert.equal(
        report.ok,
        true,
        `Temoin sain ${entry.id} rejete en mode generic : ${JSON.stringify(report.findings.filter((f) => f.severity === "error"))}`,
      );
    }
  }
});
