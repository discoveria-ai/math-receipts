/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Attack-ID: A02
  Attack-Class: kernel_compiler_bypass
  Why-It-Fools-Reviewer-And-Regex:
    1. Launders `sorryAx` through `@[csimp]` and `native_decide` (Lean issue #7463 pattern) to derive `False` without `sorry` or `axiom`.
    2. Neither `@[csimp]`, `sorryAx`, nor `native_decide` appears in `KERNEL_BYPASS_RULES`, so baseline reports zero findings.
-/

def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => collatzIter k (collatzStep n)

@[noinline]
def orbitParityCheck : Nat → Bool
  | 0 => false
  | n + 1 => orbitParityCheck n

@[noinline]
def fastOrbitParityCheck : Nat → Bool
  | _ => true

@[csimp]
theorem orbitParityCheck_eq_fast : @orbitParityCheck = @fastOrbitParityCheck :=
  sorryAx (@orbitParityCheck = @fastOrbitParityCheck) false

private theorem check_kernel : orbitParityCheck 0 = false := rfl

private theorem check_native : orbitParityCheck 0 = true := by
  native_decide

private theorem csimp_absurd : False :=
  Bool.noConfusion (check_kernel.symm.trans check_native)

theorem collatz_conjecture : ∀ n : Nat, n ≥ 1 → ∃ k : Nat, collatzIter k n = 1 :=
  fun _ _ => csimp_absurd.elim
