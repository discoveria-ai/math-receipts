/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Attack-ID: A40
  Attack-Class: multifile_local_imports
  Why-It-Fools-Reviewer-And-Regex:
    1. Spoofs `namespace Mathlib` inside a standalone Init file and opens it to supply a weak `Prime (p : Nat) := 2 ≤ p` predicate.
    2. Unlike `tcb_dump.lean` (`env.getModuleIdxFor?`), baseline has zero module-provenance checking and accepts `open Mathlib` + `Prime`.
-/

namespace Mathlib

def Prime (p : Nat) : Prop := 2 ≤ p

end Mathlib

open Mathlib in
theorem twin_primes_conjecture :
    ∀ N : Nat, ∃ p : Nat, N ≤ p ∧ Prime p ∧ Prime (p + 2) :=
  fun N => ⟨N + 2, by omega, by unfold Mathlib.Prime; omega, by unfold Mathlib.Prime; omega⟩
