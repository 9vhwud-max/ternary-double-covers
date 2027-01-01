import Ternary.SorrelCostShort

/-! An amplified rational step. -/
namespace Ternary.SorrelFlat
open Cycle Lift
set_option maxHeartbeats 14530000
set_option maxRecDepth 14536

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
def near : Rat := 1500001/1500000
def wide : Rat := 4001/4000
def step (n : Nat) := root n^192
def Span (n m : Nat) := 300000000*m≤n ∧ n≤350000000*m ∧ 1≤m

theorem stepOne (h : 0<n) : 1≤step n := pOne (above h) _

theorem raised (h : 0<n) : 2^192≤step n^n := by
  rw [step,SorrelDemand.powers]
  exact powerLe (by decide) (SorrelCost.double h) _

theorem anchor (h : 0<n) : 8≤step n^n := by
  apply Rat.le_trans _ (raised h)
  exact Rat.le_trans (by decide : (8:Rat)≤2^3) (pMono (by decide) (by decide))

end Ternary.SorrelFlat
