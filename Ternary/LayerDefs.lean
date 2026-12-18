import Ternary.Marginal

/-! Window layers and the recurrences for counting their incidences. -/
namespace Ternary.Chart
open Lower

variable {d : Nat}

def stars : {d : Nat} → Window d → Nat
  | 0, _ => 0
  | _+1, c => if c.1 = none then stars c.2 + 1 else stars c.2

theorem stars_le (c : Window d) : stars c ≤ d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := ih c.2
    rw [stars]
    split <;> omega

theorem stars_child (c : Window d) (i : Fin d) (hi : axis c i = none) (v : Fin 3) :
    stars (child c i v) + 1 = stars c := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      change c.1 = none at hi
      change stars (d := n+1) (some v, c.2) + 1 = _
      simp [stars, hi]
    | succ j =>
      have h := ih c.2 j hi
      change stars (d := n+1) (c.1, child c.2 j v) + 1 = _
      simp only [stars]
      split <;> omega

/-- Sum F over all extensions with n additional window axes. -/
def allWeight : Nat → (Nat → Nat) → Nat → Nat
  | 0, F, t => F t
  | n+1, F, t => allWeight n F (t+1) + 3 * allWeight n F t

/-- Only one fixed letter is admissible on each singleton side. -/
def costWeight : Nat → (Nat → Nat) → Nat → Nat
  | 0, F, t => F t
  | n+1, F, t => costWeight n F (t+1) + costWeight n F t

end Ternary.Chart
