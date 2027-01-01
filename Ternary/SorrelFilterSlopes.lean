import Ternary.SorrelFlatInterval

/-! Secant slopes below a fixed rational cutoff. -/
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
def slope : Rat := (121:Rat)/500*(SorrelFlat.wide^3+SorrelFlat.wide^2+SorrelFlat.wide+1)
def mount : Rat := (near^2+near+1)*tar SorrelFlat.wide

theorem rates : slope≤1 ∧ mount≤96*(1-slope) := by decide +kernel

theorem monoTar (p : 1≤Y) (h : Y≤SorrelFlat.wide) : tar Y≤tar SorrelFlat.wide := by
  have v := powerLe (by grind : 0≤Y) h 4
  unfold tar
  apply Rat.add_le_add_left.mpr
  exact Rat.mul_le_mul_of_nonneg_left (by grind) (by decide +kernel)

theorem boundTar (p : 1≤Y) (h : Y≤SorrelFlat.wide) : tar Y-1≤slope*(Y-1) := by
  have a := powerLe (by grind : 0≤Y) h 2
  have b := powerLe (by grind : 0≤Y) h 3
  have c : Y^3+Y^2+Y+1≤SorrelFlat.wide^3+SorrelFlat.wide^2+SorrelFlat.wide+1 := by grind
  have d := Rat.mul_le_mul_of_nonneg_left c (show 0≤(121:Rat)/500 by decide +kernel)
  have f := Rat.mul_le_mul_of_nonneg_right d (show 0≤Y-1 by grind)
  unfold slope tar
  grind

end Ternary.SorrelFilter
