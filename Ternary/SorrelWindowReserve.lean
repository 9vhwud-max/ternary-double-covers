import Ternary.SorrelBlockMean

/-! Enough tilted mass at the proposed threshold. -/
namespace Ternary.SorrelWindow
open Cycle Lift
set_option maxHeartbeats 14660000
set_option maxRecDepth 14666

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
variable {M A B C : Rat}
open SorrelBlock (tilt decay target decayPos targetPos tiltPos)
theorem enough (p : 0<n) (m : Nat) :
    1≤((step n^m)^n)*(decay^m)^2 := by
  have t := SorrelShifted.amp p m
  have a := Rat.mul_le_mul_of_nonneg_right t (square (decay^m))
  apply Rat.le_trans _ a
  rw [SorrelDemand.powers decay,←mulP]
  apply pOne
  exact Rat.le_trans (by decide +kernel : 1≤(2:Rat)^2*decay^2)
    (Rat.mul_le_mul_of_nonneg_right (pMono (by decide) (by decide)) (square _))

theorem two (p : 0<n) (e : b=step n^m) : 1≤bulk^n*decay^m*tilt b^n := by
  have v : 1≤b := e.symm ▸ pOne (SorrelFlat.stepOne p) m
  have u := Rat.mul_le_mul_of_nonneg_right (SorrelBlock.scale v n) (square (decay^m))
  have t := enough p m
  rw [←e] at t
  apply toPower (by decide) _ (Rat.le_of_lt
    (Rat.mul_pos (Rat.mul_pos (Rat.pow_pos SorrelSupply.bulkPos)
      (Rat.pow_pos decayPos)) (Rat.pow_pos (tiltPos v))))
  rw [oneP,mulP,mulP]
  have := Rat.le_trans t u
  grind

end Ternary.SorrelWindow
