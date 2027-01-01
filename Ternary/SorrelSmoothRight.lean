import Ternary.SorrelSmoothLeft

/-! The forward evaluation has quadratic cost after scaling. -/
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
theorem right (p : 1≤b) (q : b≤near) (h : 1≤X) (t : X≤SorrelFlat.wide) :
    diagRadius b (X^4)+half≤(b*X)*rightRate := by
  have a : 1≤b*X := by
    have v := mulLe p h (by decide) (by grind)
    rwa [Rat.one_mul] at v
  have d := mulLe q t (by grind) (by decide +kernel)
  have u := powerLe (show 0≤b*X-1 by grind)
    (show b*X-1≤near*SorrelFlat.wide-1 by grind) 2
  have j : 0≤X^2-1 := (Rat.le_iff_sub_nonneg _ _).mp (pOne h _)
  have w := powerLe (show 0≤X by grind) t 2
  have m := mulLe q (show X^2-1≤SorrelFlat.wide^2-1 by grind) j (by decide +kernel)
  have y := powerLe (Rat.mul_nonneg (show 0≤b by grind) j) m 2
  have z := SorrelPolynomial.plus b X
  have k := Rat.mul_le_mul_of_nonneg_right a (show 0≤rightRate-1 by decide +kernel)
  have v : 2*(near*SorrelFlat.wide-1)^2+
      (near*(SorrelFlat.wide^2-1))^2 ≤4*(rightRate-1) := by decide +kernel
  grind

end Ternary.SorrelSmooth
