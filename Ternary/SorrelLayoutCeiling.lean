import Ternary.SorrelLayoutCrude

/-! A uniform filtered coefficient bound. -/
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
theorem top (h : Sep I w L) (d : L.Nodup) (t : Span I.length m)
    (e : b=step I.length^m) :
    half*P I w L b (emptySet I.length) ≤
      17*bulk^I.length*b^I.length*pace^m := by
  apply Rat.le_trans (SorrelRoot.filter h d t e)
  have p : 1≤b := e.symm ▸ pOne (SorrelFlat.stepOne (by unfold Span at t; omega)) m
  apply Rat.mul_le_mul_of_nonneg_right _ (Rat.pow_nonneg (by decide +kernel))
  apply Rat.mul_le_mul_of_nonneg_right _ (Rat.pow_nonneg (by grind))
  have := crude h d
  grind

end Ternary.SorrelLayout
