import Ternary.SorrelRootDiagonal

/-! The joint bound on the empty coefficient. -/
namespace Ternary.SorrelRoot
open Cycle Lift
set_option maxHeartbeats 14630000
set_option maxRecDepth 14636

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
theorem filter (h : Sep I w L) (d : L.Nodup) (t : Span I.length m)
    (e : b=step I.length^m) :
    half*P I w L b (emptySet I.length) ≤
      (4*L.length+9*bulk^I.length)*b^I.length*pace^m := by
  have g : 0<I.length := by unfold Span at t; omega
  have s := SorrelDecay.separated h d (SorrelFlat.stepOne g)
    (SorrelFlat.anchor g) t.2.2 (rfl : step I.length^m=step I.length^m)
    (SorrelShift.family t)
  have u := SorrelClip.charge g m
  rw [←e] at s u
  apply Rat.le_trans s
  have r := diagonal h d t e
  grind

end Ternary.SorrelRoot
