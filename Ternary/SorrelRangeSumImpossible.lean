import Ternary.SorrelRangeSumCubic

/-! The threshold contradicts the cubic bound. -/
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
theorem exclude (q : M^3≤136*(bulk^n)^3*pace^m)
    (s : target n m≤M) : False := by
  have a := powerLe (Rat.le_of_lt (targetPos n m)) s 3
  have z := cube n m
  grind

end Ternary.SorrelRangeSum
