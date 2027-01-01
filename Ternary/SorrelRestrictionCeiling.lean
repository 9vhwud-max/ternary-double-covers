import Ternary.SorrelRangePositive

/-! Unit ceiling on the unit interval. -/
namespace Ternary.SorrelRestriction
open Cycle Lift
set_option maxHeartbeats 14370000
set_option maxRecDepth 14376

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelPanel (half halves)
variable {r t j : Nat} {z : Rat}
open SorrelColumn
open SorrelRange (path pass)
theorem top (p : 0≤z) (q : z≤1) (r t : Nat) : pass r t z≤1 := by
  induction r generalizing t with
  | zero => rw [SorrelRange.left]; exact Rat.le_refl
  | succ r ih =>
    induction t with
    | zero => rw [SorrelRange.right]; decide
    | succ t sh =>
      have h := Rat.mul_le_mul_of_nonneg_left (ih (t+1))
        ((Rat.le_iff_sub_nonneg _ _).mp q)
      have m := Rat.mul_le_mul_of_nonneg_left sh p
      rw [SorrelRange.split]
      grind

theorem complement (r t : Nat) (z : Rat) :
    1-pass (r+1) (t+1) z=
      (1-pass r (t+1) z)-z*(1-pass r (t+1) z)+z*(1-pass (r+1) t z) := by
  rw [SorrelRange.split]
  grind

end Ternary.SorrelRestriction
