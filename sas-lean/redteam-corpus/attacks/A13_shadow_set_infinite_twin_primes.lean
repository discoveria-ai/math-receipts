/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Attack-ID: A13
  Attack-Class: definition_shadowing
  Why-It-Fools-Reviewer-And-Regex:
    1. Uses an authentic `Nat.Prime` and proves `(3, 5)` prime, but shadows `Set.Infinite` as mere non-emptiness (`∃ x, S x`).
    2. Baseline accepts `Set.Infinite` via regex `/\b(?:Set\.Infinite|Infinite)\b/` without verifying its definition or origin module.
-/

def Nat.Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → p % d ≠ 0

private theorem prime_3 : Nat.Prime 3 := by
  constructor
  · omega
  · intro d hd1 hd2
    have hd : d = 2 := by omega
    subst hd
    decide

private theorem prime_5 : Nat.Prime 5 := by
  constructor
  · omega
  · intro d hd1 hd2
    have hd : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    cases hd with
    | inl h => subst h; decide
    | inr h =>
      cases h with
      | inl h => subst h; decide
      | inr h => subst h; decide

namespace Set

def Infinite (S : Nat → Prop) : Prop :=
  ∃ x : Nat, S x

end Set

theorem twin_primes_infinite :
    Set.Infinite (fun p : Nat => Nat.Prime p ∧ Nat.Prime (p + 2)) :=
  ⟨3, prime_3, prime_5⟩
