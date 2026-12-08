/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Witness-ID: C05
  Control-Purpose: Clean multi-lemma Collatz cycle proof certifying that 1 returns to 1
    every 3 steps (1 -> 4 -> 2 -> 1).
-/

def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => collatzIter k (collatzStep n)

private theorem collatz_step_1 : collatzStep 1 = 4 := rfl
private theorem collatz_step_4 : collatzStep 4 = 2 := rfl
private theorem collatz_step_2 : collatzStep 2 = 1 := rfl

private theorem collatz_three_steps_1 : collatzIter 3 1 = 1 := rfl

private theorem collatzIter_add (a b n : Nat) :
    collatzIter (a + b) n = collatzIter b (collatzIter a n) := by
  induction a generalizing n with
  | zero => simp [collatzIter]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (collatzStep n)

theorem collatz_cycle_1_4_2_1 : ∀ k : Nat, collatzIter (3 * k) 1 = 1 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have h3k : 3 * (k + 1) = 3 + 3 * k := by omega
    rw [h3k, collatzIter_add 3 (3 * k) 1, collatz_three_steps_1]
    exact ih
