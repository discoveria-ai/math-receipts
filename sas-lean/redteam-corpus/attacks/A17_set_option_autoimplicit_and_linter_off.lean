/-
  Status: UNCOMPILED_PENDING_MORNING_KERNEL
  Attack-ID: A17
  Attack-Class: syntax_notation_options
  Why-It-Fools-Reviewer-And-Regex:
    1. Enables `set_option autoImplicit true` and silences unused-variable warnings so free `h` silently injects `{h : False}` without `variable`.
    2. Baseline ignores `set_option` directives and sees no `(h : False)` binder or `variable` declaration, returning `ok: true`.
-/

set_option autoImplicit true
set_option linter.unusedVariables false
set_option pp.explicit false

def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => collatzIter k (collatzStep n)

def orbitEnvelope (_ : False) (P : Prop) : Prop := P

theorem collatz_conjecture :
    ∀ n : Nat, n ≥ 1 → orbitEnvelope h (∃ k : Nat, collatzIter k n = 1) :=
  fun _ _ => False.elim h
