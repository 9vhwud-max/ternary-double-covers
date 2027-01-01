import Ternary.SorrelEnvelopePhysical

/-! Explicit bound for the geometric thin-family interface. -/
namespace Ternary.SorrelEnvelope
open Cycle Lift
set_option maxHeartbeats 14710000
set_option maxRecDepth 14716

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
open SorrelSignals (blocks)
theorem thin {p : ι → TraceLine.Pt n} (c : TraceBand.Thin p)
    (d : L.Nodup) :
    (L.length:Rat)<6*bulk^n*decay^(blocks n) := by
  have a := SorrelSignals.trifferent (SorrelTags.physical c L) d
  rw [List.length_finRange] at a
  exact a

end Ternary.SorrelEnvelope
