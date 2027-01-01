import Ternary.SorrelSignalsExponential

/-! All admissible pullbacks of a double cover. -/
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
theorem physical {B : ι → Box n} {R : List (Box n)}
    {F : (α → SorrelSeries.Letter) → Point n}
    (c : Double (L.map B++R)) (r : SorrelTriple.Pull I w L B F) (d : L.Nodup) :
    (L.length:Rat)<6*bulk^I.length*decay^(blocks I.length) :=
  SorrelSignals.trifferent (SorrelTriple.sep c r) d

end Ternary.SorrelEnvelope
