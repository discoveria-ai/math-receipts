/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Witness-ID: C12
  Control-Purpose: Clean generic pure-Init proof of n < 2 ^ n with comments referencing
    sorry, axiom, and native_decide.
-/

-- Clean inductive proof: zero sorry, zero axiom, zero native_decide.

theorem two_pow_gt_n : ∀ n : Nat, n < 2 ^ n := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
    rw [hpow]
    omega
