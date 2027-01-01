import Ternary.SorrelLayoutCeiling

/-! The exponential target and the tilted mean. -/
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
def decay : Rat := 17/20
def tilt (b : Rat) := SorrelRestrict.mean (b*half)
def target (n m : Nat) := 6*bulk^n*decay^m

theorem decayPos : 0<decay := by decide +kernel
theorem cubes : pace≤decay^3 := by decide +kernel

theorem targetPos (n m : Nat) : 0<target n m :=
  Rat.mul_pos (Rat.mul_pos (by decide) (Rat.pow_pos SorrelSupply.bulkPos))
    (Rat.pow_pos decayPos)

theorem tiltPos (p : 1≤b) : 0<tilt b := by
  unfold tilt SorrelRestrict.mean
  exact Rat.mul_pos (by have := Rat.mul_pos (show 0<b by grind) (show 0<half by decide +kernel); grind)
    (by decide +kernel)

theorem mean (b : Rat) : bulk*tilt b=(1+b)*half := by
  unfold tilt SorrelRestrict.mean bulk
  have := SorrelRestrict.thirds
  have := halves
  grind

end Ternary.SorrelBlock
