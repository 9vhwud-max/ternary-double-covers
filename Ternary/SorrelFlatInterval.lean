import Ternary.SorrelFlatStep

/-! Endpoints of the geometric evaluation interval. -/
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
theorem first (h : Span n m) : step n^m≤near := by
  unfold Span at h
  rw [step,←pMul]
  exact small (by omega) (by decide +kernel) (r:=1500001) (by omega) (by decide +kernel)

theorem last (h : Span n m) : (step n^m)^384≤wide := by
  unfold Span at h
  rw [step,←pMul,←pMul]
  exact small (by omega) (by decide +kernel) (r:=4001) (by omega) (by decide +kernel)

theorem sandwiched (h : Span n m) (l : 96*m≤j) (u : j≤2*(96*m)) :
    (step n^m)^96≤step n^j ∧ step n^j≤wide := by
  have a := stepOne (n:=n) (by unfold Span at h; omega)
  constructor
  · rw [←pMul]; exact pMono a (by omega)
  apply Rat.le_trans _ (last h)
  rw [←pMul]
  exact pMono a (by omega)

end Ternary.SorrelFlat
