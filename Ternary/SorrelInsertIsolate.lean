import Ternary.SorrelInsertSubtract

/-! Cancelling the positive tilt against the square estimate. -/
namespace Ternary.SorrelInsert
open Cycle Lift
set_option maxHeartbeats 14670000
set_option maxRecDepth 14676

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
theorem isolate (p : 0<M) (_u : 0<B) (a : 0<b)
    (s : b≤B^2*A^2) (t : M^3*A^2≤4*C)
    (z : half*C≤17*B*b*x) : M^3≤136*B^3*x := by
  apply Rat.le_of_mul_le_mul_right _ a
  have l := Rat.mul_le_mul_of_nonneg_left s (Rat.le_of_lt (Rat.pow_pos (n:=3) p))
  have r := Rat.mul_le_mul_of_nonneg_left t (square B)
  have q := Rat.mul_le_mul_of_nonneg_left z (show (0:Rat)≤2 by decide)
  rw [←Rat.mul_assoc (2:Rat) half,show 2*half=1 by decide +kernel,Rat.one_mul] at q
  have g := Rat.mul_le_mul_of_nonneg_left q (square B)
  grind

end Ternary.SorrelInsert
