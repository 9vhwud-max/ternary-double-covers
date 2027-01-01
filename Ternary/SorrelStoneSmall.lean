import Ternary.SorrelSmoothRight

/-! The left diagonal charge decreases geometrically. -/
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
def pace : Rat := 61/100

theorem positive : 0<pace := by decide +kernel

theorem leftBlock (h : Span n m) :
    leftRate^n≤((101:Rat)/100)^m :=
  block (r:=350000000) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) h.2.1

theorem payLeft (h : Span n m) :
    cap^m*leftRate^n≤pace^m := by
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (leftBlock h)
    (Rat.pow_nonneg capPos))
  rw [←mulP]
  exact powerLe (by decide +kernel) (by decide +kernel) _

end Ternary.SorrelStone
