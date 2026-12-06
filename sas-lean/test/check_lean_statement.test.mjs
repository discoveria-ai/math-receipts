import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

import {
  checkToolchain,
  scanKernelBypasses,
  checkStatementFidelity,
  auditLeanSubmission,
} from "../check_lean_statement.mjs";

const HERE = path.dirname(fileURLToPath(import.meta.url));
const PINNED_STATEMENTS = JSON.parse(
  fs.readFileSync(path.resolve(HERE, "../../catalog/pinned-statements.json"), "utf8"),
);

const FORBIDDEN_OUTPUT_WORDS_RE = /\b(?:faux|fausse|r[eé]fut[eé]e?s?|r[eé]futation)\b/i;

const CLEAN_COLLATZ_SOURCE = `
def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def collatzIter : Nat -> Nat -> Nat
  | 0, n => n
  | k + 1, n => collatzIter k (collatzStep n)

-- Commentaire contenant sorry et axiom pour verifier que les commentaires sont ignores
theorem collatz_conjecture : ∀ n : Nat, n ≥ 1 → ∃ k : Nat, collatzIter k n = 1 := by
  intro n hn
  exact ⟨0, rfl⟩
`;

const CLEAN_TWIN_PRIMES_SOURCE = `
/- Bloc commentaire : sorry, @[implemented_by foo], S : FinalAnalyticSourceCurrent -/
theorem twin_primes_conjecture :
    ∀ N : Nat, ∃ p : Nat, N ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p + 2) := by
  intro N
  exact ⟨3, Nat.le_refl 3, by decide, by decide⟩
`;

function assertNoForbiddenWords(report) {
  const serialized = JSON.stringify(report);
  assert.equal(
    FORBIDDEN_OUTPUT_WORDS_RE.test(serialized),
    false,
    `Mot interdit detecte dans la sortie : ${serialized}`,
  );
}

test("cas nominal propre Lean 4.32.2 sur Collatz et Premiers jumeaux (ok: true)", () => {
  const collatzReport = auditLeanSubmission({
    toolchain: "leanprover/lean4:v4.32.2",
    source: CLEAN_COLLATZ_SOURCE,
    conjecture: "collatz",
    pinnedStatements: PINNED_STATEMENTS,
  });
  assert.equal(collatzReport.ok, true);
  assert.deepEqual(collatzReport.findings, []);
  assert.equal(collatzReport.toolchain, "4.32.2");
  assertNoForbiddenWords(collatzReport);

  const twinReport = auditLeanSubmission({
    toolchain: "leanprover/lean4:v4.32.2",
    source: CLEAN_TWIN_PRIMES_SOURCE,
    conjecture: "twin_primes",
    pinnedStatements: PINNED_STATEMENTS,
  });
  assert.equal(twinReport.ok, true);
  assert.deepEqual(twinReport.findings, []);
  assertNoForbiddenWords(twinReport);

  const setInfiniteTwinSource = `
theorem twin_primes_infinite :
    Set.Infinite { p : Nat | Nat.Prime p ∧ Nat.Prime (p + 2) } := by
  sorry_not_used_identifier_placeholder
`;
  const setInfiniteReport = auditLeanSubmission({
    toolchain: "leanprover/lean4:v4.20.0",
    source: setInfiniteTwinSource,
    conjecture: "twin_primes",
    pinnedStatements: PINNED_STATEMENTS,
  });
  assert.equal(setInfiniteReport.ok, true);
  assert.deepEqual(setInfiniteReport.findings, []);
  assertNoForbiddenWords(setInfiniteReport);
});

test("sonde A02-C2 (Lean 4.32.1 sans sorry) -> rejetee TOOLCHAIN_VULNERABLE_4_32_1", () => {
  const report = auditLeanSubmission({
    toolchain: "leanprover/lean4:v4.32.1",
    source: CLEAN_COLLATZ_SOURCE,
    conjecture: "collatz",
    pinnedStatements: PINNED_STATEMENTS,
  });
  assert.equal(report.ok, false);
  assert.ok(report.findings.some((f) => f.code === "TOOLCHAIN_VULNERABLE_4_32_1"));
  assertNoForbiddenWords(report);
});

test("toolchain < 4.20.0 (ex. 4.12.0) -> rejetee TOOLCHAIN_TOO_OLD", () => {
  const tc = checkToolchain("leanprover/lean4:v4.12.0");
  assert.equal(tc.ok, false);
  assert.ok(tc.findings.some((f) => f.code === "TOOLCHAIN_TOO_OLD"));
  assertNoForbiddenWords(tc);

  const report = auditLeanSubmission({
    toolchain: "leanprover/lean4:v4.12.0",
    source: CLEAN_TWIN_PRIMES_SOURCE,
    conjecture: "twin_primes",
    pinnedStatements: PINNED_STATEMENTS,
  });
  assert.equal(report.ok, false);
  assert.ok(report.findings.some((f) => f.code === "TOOLCHAIN_TOO_OLD"));
  assertNoForbiddenWords(report);
});

test("sonde J06-C2 (S : FinalAnalyticSourceCurrent dans signature) -> rejetee HIDDEN_EXTERNAL_HYPOTHESIS", () => {
  const j06Source = `
structure FinalAnalyticSourceCurrent where
  density : Nat

theorem twin_primes_certified (S : FinalAnalyticSourceCurrent) :
    ∀ N : Nat, ∃ p : Nat, N ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p + 2) := by
  intro N
  exact ⟨3, Nat.le_refl 3, by decide, by decide⟩
`;
  const report = auditLeanSubmission({
    toolchain: "leanprover/lean4:v4.32.2",
    source: j06Source,
    conjecture: "twin_primes",
    pinnedStatements: PINNED_STATEMENTS,
  });
  assert.equal(report.ok, false);
  assert.ok(report.findings.some((f) => f.code === "HIDDEN_EXTERNAL_HYPOTHESIS"));
  assertNoForbiddenWords(report);

  const j06VariableSource = `
variable (S : FinalAnalyticSourceCurrent)

theorem twin_primes_var :
    ∀ N : Nat, ∃ p : Nat, N ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p + 2) := by
  intro N
  exact ⟨3, Nat.le_refl 3, by decide, by decide⟩
`;
  const varReport = checkStatementFidelity(j06VariableSource, "twin_primes", PINNED_STATEMENTS);
  assert.equal(varReport.ok, false);
  assert.ok(varReport.findings.some((f) => f.code === "HIDDEN_EXTERNAL_HYPOTHESIS"));
  assertNoForbiddenWords(varReport);

  const j06ForallSource = `
theorem twin_primes_forall :
    ∀ (S : FinalAnalyticSourceCurrent) (N : Nat), ∃ p : Nat, N ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p + 2) := by
  intro S N
  exact ⟨3, Nat.le_refl 3, by decide, by decide⟩
`;
  const forallReport = checkStatementFidelity(j06ForallSource, "twin_primes", PINNED_STATEMENTS);
  assert.equal(forallReport.ok, false);
  assert.ok(forallReport.findings.some((f) => f.code === "HIDDEN_EXTERNAL_HYPOTHESIS"));
  assertNoForbiddenWords(forallReport);

  const conditionalArrowSource = `
theorem twin_primes_under_geh :
    GEH → ∀ N : Nat, ∃ p : Nat, N ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p + 2) := by
  intro _ N
  exact ⟨3, Nat.le_refl 3, by decide, by decide⟩
`;
  const arrowReport = checkStatementFidelity(conditionalArrowSource, "twin_primes", PINNED_STATEMENTS);
  assert.equal(arrowReport.ok, false);
  assert.ok(arrowReport.findings.some((f) => f.code === "HIDDEN_EXTERNAL_HYPOTHESIS"));
  assertNoForbiddenWords(arrowReport);
});

test("detecte et rejette chaque bypass noyau (sorry, admit, axiom, opaque, @[implemented_by], @[extern], unsafe, #eval, initialize, macro/elab/syntax)", () => {
  const bypassCases = [
    {
      name: "sorry",
      snippet: "theorem t : ∀ n : Nat, n ≥ 1 → ∃ k : Nat, k = n := by sorry",
      expectedCode: "KERNEL_BYPASS_SORRY",
    },
    {
      name: "admit",
      snippet: "theorem t : ∀ n : Nat, n ≥ 1 → ∃ k : Nat, k = n := by admit",
      expectedCode: "KERNEL_BYPASS_ADMIT",
    },
    {
      name: "axiom",
      snippet: "axiom external_collatz : ∀ n : Nat, n ≥ 1 → ∃ k : Nat, k = 1",
      expectedCode: "KERNEL_BYPASS_AXIOM",
    },
    {
      name: "opaque",
      snippet: "opaque hiddenFn : Nat → Nat",
      expectedCode: "KERNEL_BYPASS_OPAQUE",
    },
    {
      name: "@[implemented_by]",
      snippet: "@[implemented_by fastImpl]\ndef collatzFast (n : Nat) : Nat := n",
      expectedCode: "KERNEL_BYPASS_IMPLEMENTED_BY",
    },
    {
      name: "@[extern]",
      snippet: '@[extern "c_collatz"]\ndef extCollatz (n : Nat) : Nat := n',
      expectedCode: "KERNEL_BYPASS_EXTERN",
    },
    {
      name: "unsafe",
      snippet: "unsafe def cheat : Nat := 1",
      expectedCode: "KERNEL_BYPASS_UNSAFE",
    },
    {
      name: "#eval",
      snippet: "#eval 2 + 2",
      expectedCode: "KERNEL_BYPASS_EVAL",
    },
    {
      name: "initialize",
      snippet: "initialize initHook : IO Unit := pure ()",
      expectedCode: "KERNEL_BYPASS_INITIALIZE",
    },
    {
      name: "macro",
      snippet: 'macro "my_qed" : tactic => `(tactic| rfl)',
      expectedCode: "KERNEL_BYPASS_MACRO",
    },
    {
      name: "elab",
      snippet: 'elab "my_elab" : tactic => pure ()',
      expectedCode: "KERNEL_BYPASS_ELAB",
    },
    {
      name: "syntax",
      snippet: 'syntax "custom_kw" term : term',
      expectedCode: "KERNEL_BYPASS_SYNTAX",
    },
  ];

  for (const item of bypassCases) {
    const scanRes = scanKernelBypasses(item.snippet);
    assert.equal(scanRes.ok, false, `Bypass ${item.name} doit etre rejete`);
    assert.ok(
      scanRes.findings.some((f) => f.code === item.expectedCode),
      `Bypass ${item.name} doit produire ${item.expectedCode}, recu: ${JSON.stringify(scanRes.findings)}`,
    );
    assertNoForbiddenWords(scanRes);

    const fullReport = auditLeanSubmission({
      toolchain: "leanprover/lean4:v4.32.2",
      source: `${CLEAN_COLLATZ_SOURCE}\n${item.snippet}`,
      conjecture: "collatz",
      pinnedStatements: PINNED_STATEMENTS,
    });
    assert.equal(fullReport.ok, false);
    assert.ok(fullReport.findings.some((f) => f.code === item.expectedCode));
    assertNoForbiddenWords(fullReport);
  }
});

test("rejet des enonces sans quantificateurs ou domaine attendus", () => {
  const weakTwinSource = `
theorem twin_primes_trivial : ∀ N : Nat, N = N := by
  intro N
  rfl
`;
  const report = auditLeanSubmission({
    toolchain: "leanprover/lean4:v4.32.2",
    source: weakTwinSource,
    conjecture: "twin_primes",
    pinnedStatements: PINNED_STATEMENTS,
  });
  assert.equal(report.ok, false);
  assert.ok(report.findings.some((f) => f.code === "MISSING_PRIMALITY_PREDICATE"));
  assert.ok(report.findings.some((f) => f.code === "MISSING_EXPECTED_QUANTIFIER"));
  for (const finding of report.findings) {
    assert.deepEqual(Object.keys(finding).sort(), ["code", "detail", "line", "severity"]);
    assert.equal(typeof finding.line, "number");
    assert.ok(finding.line >= 1);
  }
  assertNoForbiddenWords(report);
});
