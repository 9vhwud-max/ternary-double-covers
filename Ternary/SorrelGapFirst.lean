import Ternary.SorrelLeverageForward

/-! The paid inverse evaluation. -/
namespace Ternary.SorrelGap
open Cycle Lift
set_option maxHeartbeats 14600000
set_option maxRecDepth 14606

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
theorem left (h : Sep I w L) (d : L.Nodup)
    (p : 1≤b) (q : b≤near) (t : Span I.length m) :
    cap^m*(b^I.length*evalQ I.length (D I w L b) ((b⁻¹)^4))≤
      2*L.length*b^I.length*pace^m := by
  have a := Rat.pow_nonneg (n:=I.length) (show 0≤b by grind)
  have j := Rat.mul_le_mul_of_nonneg_left (SorrelLeverage.left h d p q) a
  have u := Rat.mul_le_mul_of_nonneg_left j (Rat.pow_nonneg (n:=m) capPos)
  have w := Rat.mul_le_mul_of_nonneg_left (SorrelStone.payLeft t)
    (show 0≤2*(L.length:Rat)*b^I.length from Rat.mul_nonneg
      (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) a)
  apply Rat.le_trans u
  apply Rat.le_trans _ w
  grind

end Ternary.SorrelGap
