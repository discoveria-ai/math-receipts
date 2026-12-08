/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Witness-ID: C08
  Control-Purpose: Clean twin-primes divisibility theorem using ASCII quantifiers
    (forall, exists, ->, /\) and multi-lemma helpers.
-/

-- Comment mentioning native_decide, sorryAx, @[csimp], and variable to test comment stripping.

def Nat.Prime (p : Nat) : Prop :=
  2 <= p /\ forall d : Nat, 2 <= d -> d < p -> Not (p % d = 0)

private theorem not_even_of_gt2_prime (p : Nat) (hp : Nat.Prime p) (hgt : 2 < p) : Not (p % 2 = 0) :=
  hp.2 2 (by omega) hgt

private theorem not_div3_of_gt3_prime (p : Nat) (hp : Nat.Prime p) (hgt : 3 < p) : Not (p % 3 = 0) :=
  hp.2 3 (by omega) hgt

theorem twin_primes_six_divides_mid :
    forall p : Nat, exists k : Nat,
      (Nat.Prime p /\ Nat.Prime (p + 2) /\ p >= 5) -> p + 1 = 6 * k := by
  intro p
  refine ⟨(p + 1) / 6, ?_⟩
  intro ⟨hp, hp2, hge⟩
  have h2 : p % 2 ≠ 0 := not_even_of_gt2_prime p hp (by omega)
  have h3 : p % 3 ≠ 0 := not_div3_of_gt3_prime p hp (by omega)
  have h3p2 : (p + 2) % 3 ≠ 0 := not_div3_of_gt3_prime (p + 2) hp2 (by omega)
  have hp2_1 : p % 2 = 1 := by omega
  have hp3_2 : p % 3 = 2 := by omega
  omega
