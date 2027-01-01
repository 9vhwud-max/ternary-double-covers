import Ternary.SorrelClipCharge

/-! Paying both diagonal evaluations. -/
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
theorem diagonal (h : Sep I w L) (d : L.Nodup) (t : Span I.length m)
    (e : b=step I.length^m) :
    bill I.length m (D I w L b) b (b^384)≤4*L.length*b^I.length*pace^m := by
  have c := SorrelFlat.stepOne (n:=I.length) (by unfold Span at t; omega)
  have p : 1≤b := e.symm ▸ pOne c m
  have q : b≤near := e.symm ▸ SorrelFlat.first t
  have v : b^384≤SorrelFlat.wide := e.symm ▸ SorrelFlat.last t
  have a := SorrelGap.left h d p q t
  have z := SorrelGap.right h d p q (pOne p _) v t
  unfold bill
  grind

end Ternary.SorrelRoot
