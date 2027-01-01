import Ternary.SorrelStoneSmall

/-! The right diagonal charge decreases geometrically. -/
namespace Ternary.SorrelStone
open Cycle Lift
set_option maxHeartbeats 14580000
set_option maxRecDepth 14586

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
theorem rightBlock (h : Span n m) :
    rightRate^n≤((3:Rat)/2)^(96*m) := by
  have u : n≤920000*(4*(96*m)) := by unfold Span at h; omega
  have v := block (a:=rightRate) (x:=(551:Rat)/500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) u
  rw [pMul _ 4] at v
  exact Rat.le_trans v (powerLe (by decide +kernel) (by decide +kernel) _)

theorem payRight (h : Span n m) :
    cap^(96*m)*rightRate^n≤pace^m := by
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (rightBlock h)
    (Rat.pow_nonneg capPos))
  rw [←mulP,pMul]
  apply powerLe (Rat.pow_nonneg (by decide +kernel))
  exact Rat.le_trans (pDown (by decide +kernel) (by decide +kernel)
    (show 5≤96 by decide)) (by decide +kernel)

end Ternary.SorrelStone
