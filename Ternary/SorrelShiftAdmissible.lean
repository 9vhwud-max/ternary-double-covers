import Ternary.SorrelFilterPrice

/-! The entire scalar test on a rectangle with a corner removed. -/
namespace Ternary.SorrelShift
open Cycle Lift
set_option maxHeartbeats 14550000
set_option maxRecDepth 14556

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
theorem allowed (_p : 1≤b) (h : b≤near) (q : 1≤Y) (u : Y≤SorrelFlat.wide) :
    b*(half*(Y^4-1))≤1 := by
  have x := powerLe (show 0≤Y by grind) u 4
  have k := SorrelPanel.positive
  have y := Rat.mul_le_mul_of_nonneg_left (show Y^4-1≤SorrelFlat.wide^4-1 by grind) k
  have z := Rat.mul_nonneg k ((Rat.le_iff_sub_nonneg _ _).mp (pOne q 4))
  have v := mulLe h y z (by decide +kernel)
  exact Rat.le_trans v (by decide +kernel)

theorem fromBox (p : 1≤b) (h : b≤near) (l : b^96≤Y) (u : Y≤SorrelFlat.wide) :
    Fit b Y := by
  have j := Rat.le_trans (pOne p 96) l
  have t := Rat.le_trans (lower p 96) l
  rw [show ((96:Nat):Rat)=96 by decide +kernel] at t
  exact ⟨j,allowed p h j u,SorrelFilter.fitPrice p h j u (by grind)⟩

end Ternary.SorrelShift
