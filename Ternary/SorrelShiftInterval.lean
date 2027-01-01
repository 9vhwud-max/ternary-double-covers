import Ternary.SorrelShiftAdmissible

/-! All required points simultaneously pass. -/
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
theorem family (h : Span n m) : ∀ j, 96*m≤j → j≤2*(96*m) →
    Fit (step n^m) (step n^j) := by
  intro j a b
  have c := SorrelFlat.stepOne (n:=n) (by unfold Span at h; omega)
  have u := SorrelFlat.sandwiched h a b
  exact fromBox (pOne c _) (SorrelFlat.first h) u.1 u.2

end Ternary.SorrelShift
