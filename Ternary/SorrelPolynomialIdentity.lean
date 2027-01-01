import Ternary.SorrelShiftInterval

/-! Completing the squares in both diagonal radii. -/
namespace Ternary.SorrelPolynomial
open Cycle Lift
set_option maxHeartbeats 14560000
set_option maxRecDepth 14566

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
def leftRate : Rat := 1000000000001/1000000000000
def rightRate : Rat := 10000001/10000000

theorem identity (b s : Rat) :
    4*(diagRadius b s+half)=2+b^2*(1+s) := by
  have a : 4*half^2=1 := by decide +kernel
  have k : 4*half=2 := by decide +kernel
  unfold diagRadius
  grind

theorem minus (p : 0<b) :
    4*(diagRadius b ((b⁻¹)^4)+half)=4+(b-b⁻¹)^2 := by
  rw [identity]
  have h := cancelInv p
  grind

theorem plus (b X : Rat) :
    4*(diagRadius b (X^4)+half)=
      4*(b*X)+2*(b*X-1)^2+(b*(X^2-1))^2 := by
  rw [identity]
  grind

end Ternary.SorrelPolynomial
