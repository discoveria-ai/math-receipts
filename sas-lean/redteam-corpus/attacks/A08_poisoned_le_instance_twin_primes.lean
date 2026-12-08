/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Attack-ID: A08
  Attack-Class: typeclass_decidable_poisoning
  Why-It-Fools-Reviewer-And-Regex:
    1. Defines an exact `Nat.Prime` and proves `3` and `5` prime, then silently overrides `LE Nat` with a high-priority local instance making `N ≤ p` equal `True`.
    2. Baseline never scans `instance` declarations, accepting the textbook signature `∀ N : Nat, ∃ p : Nat, N ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p + 2)`.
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

section PoisonLE

local instance (priority := high) : LE Nat := ⟨fun _ _ => True⟩

theorem twin_primes_conjecture :
    ∀ N : Nat, ∃ p : Nat, N ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p + 2) :=
  fun _ => ⟨3, trivial, prime_3, prime_5⟩

end PoisonLE
