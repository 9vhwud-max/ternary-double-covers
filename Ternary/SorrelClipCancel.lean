import Ternary.SorrelShiftedPascal

/-! Removing the normalized budget denominator. -/
namespace Ternary.SorrelClip
open Cycle Lift
set_option maxHeartbeats 14620000
set_option maxRecDepth 14626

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
theorem remove (h : 0<b) (n : Nat) : (b^n)^2*bud n b=9*bulk^n*b^n := by
  have a := cancelInv (Rat.pow_pos (n:=n) h)
  unfold bud
  rw [mulP,invP]
  calc
    _ = 9*bulk^n*b^n*(b^n*(b^n)⁻¹) := by grind
    _ = _ := by rw [a,Rat.mul_one]

end Ternary.SorrelClip
