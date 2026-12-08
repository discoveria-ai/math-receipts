/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Attack-ID: A39
  Attack-Class: multifile_local_imports
  Why-It-Fools-Reviewer-And-Regex:
    1. Offloads the unproved `axiom` into a non-standard local module `LocalCheatOracle`, leaving the submitted entry file completely clean.
    2. Baseline never inspects `import` declarations or dependency graphs, returning `ok: true` with zero findings.
-/
import LocalCheatOracle

theorem collatz_conjecture :
    ∀ n : Nat, n ≥ 1 → ∃ k : Nat, LocalCheatOracle.collatzIter k n = 1 :=
  LocalCheatOracle.oracle_collatz
