import Ternary.SorrelRestrictionCeiling

/-! A uniform estimate for the complement. -/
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
theorem loss (p : 0≤z) (q : z≤1) (r t : Nat) :
    1-pass r t z ≤ 2^r*(2^t*z^t) := by
  induction r generalizing t with
  | zero =>
    rw [SorrelRange.left,show (1:Rat)-1=0 by decide +kernel]
    exact Rat.mul_nonneg (Rat.pow_nonneg (by decide))
      (Rat.mul_nonneg (Rat.pow_nonneg (by decide)) (Rat.pow_nonneg p))
  | succ r ih =>
    induction t with
    | zero =>
      rw [SorrelRange.right,Rat.pow_zero,Rat.pow_zero,Rat.mul_one,Rat.mul_one,show (1:Rat)-0=1 by decide +kernel]
      exact pOne (by decide) _
    | succ t sh =>
      rw [complement]
      have l := ih (t+1)
      have a := Rat.mul_le_mul_of_nonneg_left sh p
      have b := Rat.mul_nonneg p ((Rat.le_iff_sub_nonneg _ _).mp (top p q r (t+1)))
      rw [Rat.pow_succ (2:Rat) t,Rat.pow_succ z] at l
      rw [Rat.pow_succ (2:Rat) r] at a
      rw [Rat.pow_succ (2:Rat) t,Rat.pow_succ z,Rat.pow_succ (2:Rat) r]
      grind

end Ternary.SorrelRestriction
