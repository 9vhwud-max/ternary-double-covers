import Ternary.SorrelBlockRate

/-! The squared mean pays the tilt. -/
namespace Ternary.SorrelBlock
open Cycle Lift
set_option maxHeartbeats 14650000
set_option maxRecDepth 14656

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
theorem squareFactor (b : Rat) : b≤(bulk*tilt b)^2 := by
  rw [mean,mulP]
  have s := square (1-b)
  have a : 4*half^2=1 := by decide +kernel
  apply Rat.le_of_mul_le_mul_left (c:=4) _ (by decide)
  rw [Rat.mul_comm _ (half^2),←Rat.mul_assoc (4:Rat) (half^2),a]
  grind

theorem scale (p : 1≤b) (n : Nat) :
    b^n≤(bulk^n)^2*(tilt b^n)^2 := by
  have t := powerLe (show 0≤b by grind) (squareFactor b) n
  rw [SorrelDemand.powers,mulP,mulP] at t
  exact t

end Ternary.SorrelBlock
