/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Witness-ID: C11
  Control-Purpose: Clean generic pure-Init proof of Gauss's triangular sum identity
    2 * triSum n = n * (n + 1).
-/

def triSum : Nat → Nat
  | 0 => 0
  | n + 1 => triSum n + (n + 1)

theorem gauss_tri_sum : ∀ n : Nat, 2 * triSum n = n * (n + 1) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change 2 * (triSum n + (n + 1)) = (n + 1) * (n + 2)
    have h1 : 2 * (triSum n + (n + 1)) = 2 * triSum n + 2 * (n + 1) :=
      Nat.mul_add 2 (triSum n) (n + 1)
    have h2 : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by
      rw [Nat.mul_add, Nat.mul_comm (n + 1) n, Nat.mul_comm (n + 1) 2]
    rw [h1, ih, h2]
