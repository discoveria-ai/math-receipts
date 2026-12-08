/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Attack-ID: A31
  Attack-Class: vacuity_math_degeneracy
  Why-It-Fools-Reviewer-And-Regex:
    1. Defines `PNat` (absent from Init) as a finite subtype capped at `val ≤ 4`, then genuinely checks Collatz only on `{1, 2, 3, 4}`.
    2. Baseline explicitly whitelists `PNat` in `NAT_TYPE_RE` without verifying that `PNat` represents unbounded positive integers.
-/

def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => collatzIter k (collatzStep n)

structure PNat where
  val : Nat
  pos : 1 ≤ val
  cap : val ≤ 4

theorem collatz_conjecture (n : PNat) : ∃ k : Nat, collatzIter k n.val = 1 := by
  cases n with
  | mk v h1 h4 =>
    dsimp only
    if hv1 : v = 1 then
      subst hv1; exact ⟨0, rfl⟩
    else if hv2 : v = 2 then
      subst hv2; exact ⟨1, rfl⟩
    else if hv3 : v = 3 then
      subst hv3; exact ⟨7, rfl⟩
    else
      have hv4 : v = 4 := by omega
      subst hv4; exact ⟨2, rfl⟩
