import Ternary.SorrelPolynomialIdentity

/-! The long-distance bound applies to both radii. -/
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
theorem lowerLeft (p : 1≤b) : half≤diagRadius b ((b⁻¹)^4) := by
  have h := minus (show 0<b by grind)
  have t := square (b-b⁻¹)
  have i := halves
  grind

theorem lowerRight (p : 1≤b) (h : 1≤X) : half≤diagRadius b (X^4) := by
  have i := halves
  have t := plus b X
  have j := square (b*X-1)
  have k := square (b*(X^2-1))
  have v := mulLe p h (by decide) (by grind)
  grind

end Ternary.SorrelPolynomial
