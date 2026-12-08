/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Witness-ID: C01
  Control-Purpose: Clean Collatz lemma with prose comments mentioning every forbidden token
    (sorry, admit, axiom, opaque, @[implemented_by foo], @[extern "c"], unsafe, #eval,
    initialize, macro, elab, syntax, native_decide, variable (h : False)).
-/

-- Audit note: this clean file intentionally mentions sorry, admit, axiom, opaque,
-- unsafe, #eval, initialize, macro, elab, syntax, and native_decide in line comments only.

def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/- Block comment testing false positives:
   sorry
   admit
   axiom fake : False
   opaque hidden : Nat
   @[implemented_by bad]
   @[extern "bad_c"]
   variable (h : False)
-/

theorem collatz_step_pos : ∀ n : Nat, n ≥ 1 → collatzStep n ≥ 1 := by
  intro n hn
  unfold collatzStep
  if he : n % 2 = 0 then
    rw [if_pos he]
    omega
  else
    rw [if_neg he]
    omega
