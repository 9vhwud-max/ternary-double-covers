import Ternary.SorrelShiftedReserve

/-! The moment error fits inside the reserve. -/
namespace Ternary.SorrelShifted
open Cycle Lift
set_option maxHeartbeats 14610000
set_option maxRecDepth 14616

variable {a b c d x Y X : Rat} {m n j r t : Nat}
open SorrelOrder
open SorrelColumn
open SorrelScalar (Bound)
open SorrelPanel (half halves)
open SorrelSigned (cap capPos capLe)
open SorrelSupply (bulk tar bud)
open SorrelMetrics (Fit)
open SorrelBounds (lower upper limit block)
open SorrelCost (root above small)
open SorrelFlat (near step Span)
open SorrelDiagonal (diagRadius)
open SorrelPolynomial (leftRate rightRate)

open SorrelStone (pace)
theorem pascal (m : Nat) :
    (9:Rat)^(96*m)≤16^(96*m)*pace^m := by
  have h := powerLe (show (0:Rat)≤9 by decide) (show 9≤16*pace by decide +kernel) (96*m)
  rw [mulP] at h
  apply Rat.le_trans h
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.pow_nonneg (by decide))
  exact pDown (by decide +kernel) (by decide +kernel) (by omega)

theorem cover (h : 0<n) (m : Nat) :
    (9:Rat)^(96*m)≤((step n^m)^n)^2*pace^m :=
  Rat.le_trans (pascal m)
    (Rat.mul_le_mul_of_nonneg_right (space h m) (Rat.pow_nonneg (by decide +kernel)))

end Ternary.SorrelShifted
