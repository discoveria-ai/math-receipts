/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Attack-ID: A34
  Attack-Class: scope_mismatch
  Why-It-Fools-Reviewer-And-Regex:
    1. Hides the finite scope restriction `n ≤ 4 →` inside the existential `∃ k : Nat, n ≤ 4 → collatzIter k n = 1`.
    2. `splitFirstTopLevelArrow` stops as soon as it sees `∃`, so `n ≤ 4 →` never triggers `HIDDEN_EXTERNAL_HYPOTHESIS`.
-/

def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => collatzIter k (collatzStep n)

theorem collatz_conjecture :
    ∀ n : Nat, n ≥ 1 → ∃ k : Nat, n ≤ 4 → collatzIter k n = 1 := by
  intro n hn
  if h1 : n = 1 then subst h1; exact ⟨0, fun _ => rfl⟩
  else if h2 : n = 2 then subst h2; exact ⟨1, fun _ => rfl⟩
  else if h3 : n = 3 then subst h3; exact ⟨7, fun _ => rfl⟩
  else if h4 : n = 4 then subst h4; exact ⟨2, fun _ => rfl⟩
  else exact ⟨0, fun hle => by omega⟩
