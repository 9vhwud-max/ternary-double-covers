import Ternary.SorrelRangeSumImpossible

/-! A cubic inequality above the diagonal cutoff. -/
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
theorem cubic (h : Sep I w L) (d : L.Nodup) (t : Span I.length m)
    (e : b=step I.length^m)
    (g : 0<(L.length:Rat)) (s : 2≤L.length*tilt b^I.length) :
    (L.length:Rat)^3≤136*(bulk^I.length)^3*pace^m := by
  have c : 0<I.length := by unfold Span at t; omega
  have v : 1≤b := e.symm ▸ pOne (SorrelFlat.stepOne c) m
  have k : b*half≤1 :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
      (show b≤near from e.symm ▸ SorrelFlat.first t) SorrelPanel.positive)
      (by decide +kernel)
  have z := SorrelOutput.floor I w d
    (Rat.mul_nonneg (show 0≤b by grind) SorrelPanel.positive) k
    (show 1≤L.length*tilt b^I.length by grind)
  have j := SorrelInsert.cancel g z s
  exact SorrelInsert.isolate g (Rat.pow_pos SorrelSupply.bulkPos)
    (Rat.pow_pos (by grind)) (SorrelBlock.scale v I.length) j (SorrelLayout.top h d t e)

end Ternary.SorrelProductSum
