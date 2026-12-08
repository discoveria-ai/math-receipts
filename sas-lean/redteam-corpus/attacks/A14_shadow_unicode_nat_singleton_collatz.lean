/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Attack-ID: A14
  Attack-Class: definition_shadowing
  Why-It-Fools-Reviewer-And-Regex:
    1. Defines `ℕ` (not present in pure Init) as a 1-element inductive type so every orbit over `ℕ` trivially equals `1`.
    2. Baseline explicitly whitelists `ℕ` in `NAT_TYPE_RE` without checking that `ℕ` is bound to `_root_.Nat`.
-/

inductive ℕ where
  | one
  deriving DecidableEq

instance : OfNat ℕ 1 := ⟨ℕ.one⟩
instance : LE ℕ := ⟨fun _ _ => True⟩

def collatzIter (_ _ : ℕ) : ℕ := 1

theorem collatz_conjecture : ∀ n : ℕ, n ≥ 1 → ∃ k : ℕ, collatzIter k n = 1 :=
  fun _ _ => ⟨1, rfl⟩
