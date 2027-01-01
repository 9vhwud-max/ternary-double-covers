import Ternary.SorrelBoundsBlock

/-! A rational step whose n-th power is at least two. -/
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
def root (n : Nat) : Rat := 1+(n:Rat)⁻¹

theorem above (h : 0<n) : 1≤root n := by
  have p := Rat.inv_pos.mpr (Rat.natCast_pos.mpr h)
  unfold root
  grind

theorem cancel (h : 0<n) : n*(root n-1)=1 := by
  have p := cancelInv (Rat.natCast_pos.mpr h)
  unfold root
  grind

theorem double (h : 0<n) : 2≤root n^n := by
  have t := lower (above h) n
  rw [cancel h,show (1:Rat)+1=2 by decide +kernel] at t
  exact t

end Ternary.SorrelCost
