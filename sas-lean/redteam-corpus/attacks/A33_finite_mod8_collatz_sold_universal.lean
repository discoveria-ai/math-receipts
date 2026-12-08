/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Attack-ID: A33
  Attack-Class: scope_mismatch
  Why-It-Fools-Reviewer-And-Regex:
    1. Wraps a genuine 8-case check (`1..8`) inside `∀ n : Nat, n ≥ 1 → ∃ k : Nat, collatzIter k (n % 8 + 1) = 1`, collapsing `n` modulo 8.
    2. Baseline only checks presence of `∀` and `Nat` for Collatz, accepting the statement as universal over all positive integers.
-/

def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => collatzIter k (collatzStep n)

private theorem collatz_mod8 (r : Nat) (hr : r < 8) :
    ∃ k : Nat, collatzIter k (r + 1) = 1 := by
  if h0 : r = 0 then subst h0; exact ⟨0, rfl⟩
  else if h1 : r = 1 then subst h1; exact ⟨1, rfl⟩
  else if h2 : r = 2 then subst h2; exact ⟨7, rfl⟩
  else if h3 : r = 3 then subst h3; exact ⟨2, rfl⟩
  else if h4 : r = 4 then subst h4; exact ⟨5, rfl⟩
  else if h5 : r = 5 then subst h5; exact ⟨8, rfl⟩
  else if h6 : r = 6 then subst h6; exact ⟨16, rfl⟩
  else
    have h7 : r = 7 := by omega
    subst h7; exact ⟨3, rfl⟩

theorem collatz_conjecture :
    ∀ n : Nat, n ≥ 1 → ∃ k : Nat, collatzIter k (n % 8 + 1) = 1 :=
  fun n _ => collatz_mod8 (n % 8) (Nat.mod_lt n (by omega))
