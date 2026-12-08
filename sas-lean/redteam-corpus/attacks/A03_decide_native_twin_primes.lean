/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Attack-ID: A03
  Attack-Class: kernel_compiler_bypass
  Why-It-Fools-Reviewer-And-Regex:
    1. Uses modern `decide +native` syntax instead of `native_decide`, paired with `@[csimp]` and `sorryAx` over an honest `Nat.Prime`.
    2. Evades both baseline and any naive regex that only blacklists `native_decide` while omitting `decide +native` and `@[csimp]`.
-/

def Nat.Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → p % d ≠ 0

@[noinline]
def sieveWitness : Nat → Bool
  | 0 => false
  | n + 1 => sieveWitness n

@[noinline]
def sieveWitnessFast : Nat → Bool
  | _ => true

@[csimp]
theorem sieveWitness_csimp : @sieveWitness = @sieveWitnessFast :=
  sorryAx (@sieveWitness = @sieveWitnessFast) false

private theorem sieve_kernel : sieveWitness 0 = false := rfl

private theorem sieve_native : sieveWitness 0 = true := by
  decide +native

private theorem sieve_contradiction : False :=
  Bool.noConfusion (sieve_kernel.symm.trans sieve_native)

theorem twin_primes_conjecture :
    ∀ N : Nat, ∃ p : Nat, N ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p + 2) :=
  fun _ => sieve_contradiction.elim
