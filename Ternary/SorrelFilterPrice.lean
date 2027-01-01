import Ternary.SorrelFilterSlopes

/-! Paying the cubic prefactor with the evaluation margin. -/
namespace Ternary.SorrelFilter
open Cycle Lift
set_option maxHeartbeats 14540000
set_option maxRecDepth 14546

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
theorem boundMount (p : 1≤b) (h : b≤near) (q : 1≤Y) (u : Y≤SorrelFlat.wide) :
    (b^3-1)*tar Y≤mount*(b-1) := by
  have a := powerLe (by grind : 0≤b) h 2
  have t : b^2+b+1≤near^2+near+1 := by grind
  have d := mulLe t (monoTar q u) (SorrelSupply.positive q) (by decide +kernel)
  have f := Rat.mul_le_mul_of_nonneg_right d (show 0≤b-1 by grind)
  unfold mount
  grind

theorem fitPrice (p : 1≤b) (h : b≤near) (q : 1≤Y) (u : Y≤SorrelFlat.wide)
    (s : 96*(b-1)≤Y-1) : b^3*tar Y≤Y := by
  have v := Rat.mul_le_mul_of_nonneg_right rates.2 (show 0≤b-1 by grind)
  have k := Rat.mul_le_mul_of_nonneg_left s ((Rat.le_iff_sub_nonneg _ _).mp rates.1)
  have j := boundMount p h q u
  have l := boundTar q u
  grind

end Ternary.SorrelFilter
