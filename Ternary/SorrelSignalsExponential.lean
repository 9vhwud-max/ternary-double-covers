import Ternary.SorrelSignalsShort

/-! A finite exponential trifference bound. -/
namespace Ternary.SorrelSignals
open Cycle Lift
set_option maxHeartbeats 14700000
set_option maxRecDepth 14706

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
theorem trifferent (h : Sep I w L) (d : L.Nodup) :
    (L.length:Rat)<6*bulk^I.length*decay^(blocks I.length) := by
  change (L.length:Rat)<target I.length (blocks I.length)
  by_cases p : 7≤blocks I.length
  · exact SorrelProductSum.strict h d (range _ p)
  have c := SorrelLayout.crude h d
  have t := short I.length (m:=blocks I.length) (by omega)
  grind

end Ternary.SorrelSignals
