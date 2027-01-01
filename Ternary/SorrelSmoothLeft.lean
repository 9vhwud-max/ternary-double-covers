import Ternary.SorrelPolynomialRegime

/-! The inverse evaluation has quadratic cost. -/
namespace Ternary.SorrelSmooth
open Cycle Lift
set_option maxHeartbeats 14570000
set_option maxRecDepth 14576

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
theorem smallLoss (p : 1≤b) (q : b≤near) :
    0≤b-b⁻¹ ∧ b-b⁻¹≤2*(near-1) := by
  have v := invSmall p
  have k := cancelInv (show 0<b by grind)
  have u := Rat.mul_nonneg (show 0≤b-1 by grind) (show 0≤1-b⁻¹ by grind)
  constructor <;> grind

theorem left (p : 1≤b) (q : b≤near) :
    diagRadius b ((b⁻¹)^4)+half≤leftRate := by
  have z := smallLoss p q
  have k := powerLe z.1 z.2 2
  have a := SorrelPolynomial.minus (show 0<b by grind)
  have t : 4+(2*(near-1))^2≤4*leftRate := by decide +kernel
  grind

end Ternary.SorrelSmooth
