import Ternary.SorrelWindowReserve

/-! The subtraction of the diagonal costs at most half. -/
namespace Ternary.SorrelWindow
open Cycle Lift
set_option maxHeartbeats 14660000
set_option maxRecDepth 14666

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
variable {M A B C : Rat}
open SorrelBlock (tilt decay target decayPos targetPos tiltPos)
theorem start (p : 0<n) (e : b=step n^m)
    (q : target n m≤M) : 2≤M*tilt b^n := by
  have v : 1≤b := e.symm ▸ pOne (SorrelFlat.stepOne p) m
  have u := Rat.mul_le_mul_of_nonneg_right q (Rat.le_of_lt (Rat.pow_pos (n:=n) (tiltPos v)))
  have j := two p e
  unfold target at u
  grind

end Ternary.SorrelWindow
