import Ternary.SorrelRootTogether

/-! The unfiltered estimate for comparison. -/
namespace Ternary.SorrelLayout
open Cycle Lift
set_option maxHeartbeats 14640000
set_option maxRecDepth 14646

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
theorem crude (h : Sep I w L) (d : L.Nodup) :
    (L.length:Rat)≤2*bulk^I.length := by
  rw [show bulk=1+half by decide +kernel]
  exact SorrelCap.simple h d

end Ternary.SorrelLayout
