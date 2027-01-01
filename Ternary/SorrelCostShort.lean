import Ternary.SorrelCostRoot

/-! Controlling its short powers. -/
namespace Ternary.SorrelCost
open Cycle Lift
set_option maxHeartbeats 14520000
set_option maxRecDepth 14526

variable {a b c d x Y X : Rat} {m n j r t : Nat}
open SorrelOrder
open SorrelColumn
open SorrelScalar (Bound)
open SorrelPanel (half halves)
open SorrelSigned (cap capPos capLe)
open SorrelSupply (bulk tar bud)
open SorrelMetrics (Fit)
open SorrelBounds (lower upper limit block)
theorem small (h : 0<n) (g : 1≤x) (t : r*j≤n)
    (q : x=(x-1)*(r:Rat)) : root n^j≤x := by
  apply limit (above h) g
  have a := Rat.natCast_le_natCast.mpr t
  rw [Rat.natCast_mul] at a
  have v := Rat.mul_le_mul_of_nonneg_right a
    ((Rat.le_iff_sub_nonneg _ _).mp (above h))
  rw [cancel h] at v
  have y := Rat.mul_le_mul_of_nonneg_left v (show 0≤x-1 by grind)
  grind

end Ternary.SorrelCost
