import Ternary.SorrelBoundsBernoulli

/-! Upper powers by equal blocks. -/
namespace Ternary.SorrelBounds
open Cycle Lift
set_option maxHeartbeats 14510000
set_option maxRecDepth 14516

variable {a b c d x Y X : Rat} {m n j r t : Nat}
open SorrelOrder
open SorrelColumn
open SorrelScalar (Bound)
open SorrelPanel (half halves)
open SorrelSigned (cap capPos capLe)
open SorrelSupply (bulk tar bud)
open SorrelMetrics (Fit)
theorem limit (h : 1≤a) (p : 1≤x) (k : x*n*(a-1)≤x-1) :
    a^n≤x := by
  have v := Rat.mul_le_mul_of_nonneg_left k (Rat.pow_nonneg (n:=n) (show 0≤a by grind))
  have u := Rat.mul_le_mul_of_nonneg_left (upper h n) (show 0≤x by grind)
  grind

theorem block (h : 1≤a) (p : 1≤x) (k : x*r*(a-1)≤x-1)
    (z : n≤r*m) : a^n≤x^m := by
  apply Rat.le_trans (pMono h z)
  rw [pMul]
  exact powerLe (Rat.pow_nonneg (by grind)) (limit h p k) _

end Ternary.SorrelBounds
