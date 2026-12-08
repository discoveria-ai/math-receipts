/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Witness-ID: C06
  Control-Purpose: Clean, complete pure-Init proof of Euclid's infinitude of primes
    (foundational lemma for twin-primes work) with zero axioms and zero sorry.
-/

def Nat.Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → p % d ≠ 0

private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem fact_pos (n : Nat) : 1 ≤ fact n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    unfold fact
    have hmul : 1 * 1 ≤ (n + 1) * fact n := Nat.mul_le_mul (by omega) ih
    omega

private theorem mod_mul_eq_zero {a b k : Nat} (hb : b % k = 0) : (a * b) % k = 0 := by
  rw [Nat.mul_mod, hb, Nat.mul_zero, Nat.zero_mod]

private theorem dvd_fact {k n : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) : fact n % k = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    if hkeq : k = n + 1 then
      subst hkeq
      unfold fact
      rw [Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod]
    else
      unfold fact
      exact mod_mul_eq_zero (ih (by omega))

private def smallestDiv (m d : Nat) : Nat → Nat
  | 0 => m
  | fuel + 1 =>
    if m % d = 0 then d else smallestDiv m (d + 1) fuel

private theorem smallestDiv_ge (m : Nat) :
    ∀ fuel d : Nat, d ≤ m → d ≤ smallestDiv m d fuel
  | 0, d, hdm => hdm
  | fuel + 1, d, hdm => by
    unfold smallestDiv
    if hdiv : m % d = 0 then
      rw [if_pos hdiv]
      exact Nat.le_refl d
    else
      have hlt : d + 1 ≤ m := by
        if heq : d = m then
          subst heq
          exact absurd (Nat.mod_self d) hdiv
        else
          omega
      rw [if_neg hdiv]
      have hrec := smallestDiv_ge m fuel (d + 1) hlt
      omega

private theorem smallestDiv_le (m : Nat) :
    ∀ fuel d : Nat, d ≤ m → smallestDiv m d fuel ≤ m
  | 0, _, _ => Nat.le_refl m
  | fuel + 1, d, hdm => by
    unfold smallestDiv
    if hdiv : m % d = 0 then
      rw [if_pos hdiv]
      exact hdm
    else
      have hlt : d + 1 ≤ m := by
        if heq : d = m then
          subst heq
          exact absurd (Nat.mod_self d) hdiv
        else
          omega
      rw [if_neg hdiv]
      exact smallestDiv_le m fuel (d + 1) hlt

private theorem smallestDiv_dvd (m : Nat) :
    ∀ fuel d : Nat, m % smallestDiv m d fuel = 0
  | 0, _ => Nat.mod_self m
  | fuel + 1, d => by
    unfold smallestDiv
    if hdiv : m % d = 0 then
      rw [if_pos hdiv]
      exact hdiv
    else
      rw [if_neg hdiv]
      exact smallestDiv_dvd m fuel (d + 1)

private theorem smallestDiv_min (m : Nat) :
    ∀ fuel d : Nat, ∀ k : Nat,
      d ≤ k → k < smallestDiv m d fuel → k < d + fuel → m % k ≠ 0
  | 0, d, k, hdk, _, hklt => by omega
  | fuel + 1, d, k, hdk, hks, hklt => by
    unfold smallestDiv at hks
    if hdiv : m % d = 0 then
      rw [if_pos hdiv] at hks
      omega
    else
      rw [if_neg hdiv] at hks
      if hkd : k = d then
        subst hkd
        exact hdiv
      else
        exact smallestDiv_min m fuel (d + 1) k (by omega) hks (by omega)

private theorem dvd_trans_mod {a b c : Nat} (hab : a % b = 0) (hbc : b % c = 0) :
    a % c = 0 := by
  have h1 : a = b * (a / b) := by
    have hdiv := Nat.div_add_mod a b
    omega
  rw [h1, Nat.mul_comm]
  exact mod_mul_eq_zero hbc

private theorem smallestDiv_prime (m : Nat) (hm : 2 ≤ m) :
    Nat.Prime (smallestDiv m 2 m) := by
  constructor
  · exact smallestDiv_ge m m 2 hm
  · intro d hd1 hd2 hmod
    have hle : smallestDiv m 2 m ≤ m := smallestDiv_le m m 2 hm
    have hnot : m % d ≠ 0 := smallestDiv_min m m 2 d hd1 hd2 (by omega)
    exact hnot (dvd_trans_mod (smallestDiv_dvd m m 2) hmod)

private theorem mod_succ_of_mod_eq_zero {a p : Nat} (hp : 2 ≤ p) (ha : a % p = 0) :
    (a + 1) % p = 1 := by
  have h1 : a = p * (a / p) := by
    have hdiv := Nat.div_add_mod a p
    omega
  rw [h1, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem twin_primes_base_euclid_infinitude :
    ∀ N : Nat, ∃ p : Nat, N ≤ p ∧ Nat.Prime p := by
  intro N
  have hm : 2 ≤ fact N + 1 := by
    have hfp := fact_pos N
    omega
  refine ⟨smallestDiv (fact N + 1) 2 (fact N + 1), ?_, smallestDiv_prime (fact N + 1) hm⟩
  have hge : 2 ≤ smallestDiv (fact N + 1) 2 (fact N + 1) :=
    smallestDiv_ge (fact N + 1) (fact N + 1) 2 hm
  have hdvd : (fact N + 1) % smallestDiv (fact N + 1) 2 (fact N + 1) = 0 :=
    smallestDiv_dvd (fact N + 1) (fact N + 1) 2
  if hle : smallestDiv (fact N + 1) 2 (fact N + 1) ≤ N then
    exfalso
    have hfac : fact N % smallestDiv (fact N + 1) 2 (fact N + 1) = 0 :=
      dvd_fact (by omega) hle
    have h2 : (fact N + 1) % smallestDiv (fact N + 1) 2 (fact N + 1) = 1 :=
      mod_succ_of_mod_eq_zero hge hfac
    omega
  else
    omega
