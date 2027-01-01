import Ternary.SorrelStoneLarge

/-! A first bound on the inverse evaluation. -/
namespace Ternary.SorrelLeverage
open Cycle Lift
set_option maxHeartbeats 14590000
set_option maxRecDepth 14596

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
theorem left (h : Sep I w L) (d : L.Nodup) (p : 1≤b) (q : b≤near) :
    evalQ I.length (D I w L b) ((b⁻¹)^4)≤
      L.length*(2*leftRate^I.length) := by
  have a := SorrelPolynomial.lowerLeft p
  apply Rat.le_trans (SorrelDiagonal.upper h d a)
  apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
  apply Rat.mul_le_mul_of_nonneg_left _ (by decide)
  exact powerLe (by have := halves; grind) (SorrelSmooth.left p q) _

end Ternary.SorrelLeverage
