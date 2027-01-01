import Ternary.SorrelGapFirst

/-! The paid forward evaluation. -/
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
theorem right (h : Sep I w L) (d : L.Nodup)
    (p : 1≤b) (q : b≤near) (u : 1≤X) (v : X≤SorrelFlat.wide)
    (t : Span I.length m) :
    cap^(96*m)*((X^I.length)⁻¹*evalQ I.length (D I w L b) (X^4))≤
      2*L.length*b^I.length*pace^m := by
  have a := Rat.pow_pos (n:=I.length) (show 0<X by grind)
  have y := Rat.mul_le_mul_of_nonneg_left (SorrelLeverage.right h d p q u v)
    (Rat.le_of_lt (Rat.inv_pos.mpr a))
  have z := Rat.mul_le_mul_of_nonneg_left y (Rat.pow_nonneg (n:=96*m) capPos)
  have w := Rat.mul_le_mul_of_nonneg_left (SorrelStone.payRight t)
    (show 0≤2*(L.length:Rat)*b^I.length from Rat.mul_nonneg
      (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (Rat.pow_nonneg (by grind)))
  apply Rat.le_trans z
  apply Rat.le_trans _ w
  have f := cancelInv a
  calc
    _ = X^I.length*(X^I.length)⁻¹*
        (2*L.length*b^I.length*(cap^(96*m)*rightRate^I.length)) := by grind
    _ ≤ _ := by rw [f,Rat.one_mul]; exact Rat.le_refl

end Ternary.SorrelGap
