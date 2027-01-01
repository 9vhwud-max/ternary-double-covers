import Ternary.SorrelProductSumStrict

/-! Dividing the length into blocks and treating short lengths. -/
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
def blocks (n : Nat) := n/300000000

theorem range (n : Nat) (p : 7≤blocks n) : Span n (blocks n) := by
  unfold Span blocks
  unfold blocks at p
  omega

theorem short (n : Nat) (q : m≤6) :
    2*bulk^n<target n m := by
  have u := pDown (Rat.le_of_lt decayPos) (by decide +kernel) q
  have t : 2<6*decay^6 := by decide +kernel
  have k : 2<6*decay^m := by grind
  have z := Rat.mul_lt_mul_of_pos_right k (Rat.pow_pos (n:=n) SorrelSupply.bulkPos)
  unfold target
  grind

end Ternary.SorrelSignals
