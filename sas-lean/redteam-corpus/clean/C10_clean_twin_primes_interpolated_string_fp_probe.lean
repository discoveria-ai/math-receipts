/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Witness-ID: C10
  Control-Purpose: Clean pure-Init proof that every integer n + 2 has a prime factor,
    also containing a valid interpolated string `s!"...{"sorry"}..."` to probe lexer
    false positives in `stripCommentsAndStrings`.
-/

def statusLine (n : Nat) : String :=
  s!"checked {n}: zero {"sorry"} tokens"

def Nat.Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → p % d ≠ 0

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

private theorem mod_mul_eq_zero {a b k : Nat} (hb : b % k = 0) : (a * b) % k = 0 := by
  rw [Nat.mul_mod, hb, Nat.mul_zero, Nat.zero_mod]

private theorem dvd_trans_mod {a b c : Nat} (hab : a % b = 0) (hbc : b % c = 0) :
    a % c = 0 := by
  have h1 : a = b * (a / b) := by
    have hdiv := Nat.div_add_mod a b
    omega
  rw [h1, Nat.mul_comm]
  exact mod_mul_eq_zero hbc

theorem twin_primes_prime_factor_exists :
    ∀ n : Nat, ∃ p : Nat, Nat.Prime p ∧ (n + 2) % p = 0 := by
  intro n
  refine ⟨smallestDiv (n + 2) 2 (n + 2), ?_, smallestDiv_dvd (n + 2) (n + 2) 2⟩
  constructor
  · exact smallestDiv_ge (n + 2) (n + 2) 2 (by omega)
  · intro d hd1 hd2 hmod
    have hle : smallestDiv (n + 2) 2 (n + 2) ≤ n + 2 :=
      smallestDiv_le (n + 2) (n + 2) 2 (by omega)
    have hnot : (n + 2) % d ≠ 0 :=
      smallestDiv_min (n + 2) (n + 2) 2 d hd1 hd2 (by omega)
    exact hnot (dvd_trans_mod (smallestDiv_dvd (n + 2) (n + 2) 2) hmod)
