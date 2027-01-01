import Ternary.SorrelInsertIsolate

/-! The target exceeds the cubic bound. -/
namespace Ternary.SorrelRangeSum
open Cycle Lift
set_option maxHeartbeats 14680000
set_option maxRecDepth 14686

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
theorem cube (n m : Nat) :
    136*(bulk^n)^3*pace^m < target n m^3 := by
  have h := powerLe (Rat.le_of_lt SorrelStone.positive) SorrelBlock.cubes m
  rw [SorrelDemand.powers] at h
  have a := Rat.mul_le_mul_of_nonneg_left h
    (show 0≤136*(bulk^n)^3 from Rat.mul_nonneg (by decide)
      (Rat.pow_nonneg (Rat.pow_nonneg (by decide +kernel))))
  have b := Rat.mul_lt_mul_of_pos_right (show (136:Rat)<6^3 by decide +kernel)
    (Rat.mul_pos (Rat.pow_pos (n:=3) (Rat.pow_pos (n:=n) SorrelSupply.bulkPos))
      (Rat.pow_pos (n:=3) (Rat.pow_pos (n:=m) decayPos)))
  unfold target
  rw [mulP,mulP]
  grind

end Ternary.SorrelRangeSum
