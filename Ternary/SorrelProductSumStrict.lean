import Ternary.SorrelProductSumMass

/-! Strict upper bound on a long block interval. -/
namespace Ternary.SorrelProductSum
open Cycle Lift
set_option maxHeartbeats 14690000
set_option maxRecDepth 14696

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
open SorrelCorner (evalQ)
open SorrelOutput (D P)
open SorrelReduction (bill)
variable {α ι : Type}
open SorrelSeries (Code)
open SorrelTags (Sep)
variable [DecidableEq ι] {w : Code ι α} {I : List α} {L : List ι}

open SorrelCorner (emptySet)

open SorrelBlock (tilt decay target decayPos targetPos tiltPos)
theorem strict (h : Sep I w L) (d : L.Nodup) (t : Span I.length m) :
    (L.length:Rat)<target I.length m := by
  apply Rat.not_le.mp
  intro q
  have p : 0<I.length := by unfold Span at t; omega
  have a := SorrelWindow.start p (rfl : step I.length^m=step I.length^m) q
  have v : 0<(L.length:Rat) := by have := targetPos I.length m; grind
  exact SorrelRangeSum.exclude (cubic h d t rfl v a) q

end Ternary.SorrelProductSum
