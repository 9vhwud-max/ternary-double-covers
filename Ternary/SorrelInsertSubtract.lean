import Ternary.SorrelWindowStart

/-! Extracting a cubic lower term from the row count. -/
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
theorem scale (p : 0≤M) (s : 2≤M*A) :
    M^4*A^2 ≤ 4*(M*(M*A-1))^2 := by
  have t := powerLe (show 0≤M*(M*A) from Rat.mul_nonneg p (by grind))
    (show M*(M*A)≤2*(M*(M*A-1)) from
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (show M*A≤2*(M*A-1) by grind) p)
        (show M*(2*(M*A-1))≤_ by grind)) 2
  grind

theorem cancel (p : 0<M) (h : (M*(M*A-1))^2≤M*C)
    (s : 2≤M*A) : M^3*A^2 ≤4*C := by
  apply Rat.le_of_mul_le_mul_left _ p
  have t := scale (Rat.le_of_lt p) s
  grind

end Ternary.SorrelInsert
