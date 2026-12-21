import Ternary.SurgeMixed

namespace Ternary.Surge
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot
open scoped Classical
set_option maxHeartbeats 4000000

theorem eighteen : census 1 1 (Prism.activeTest Mixed.B) = 18 := by
  decide +kernel

theorem visibleReal : Visible Mixed.realCover := by
  unfold Visible
  have noneLeft (i) (A : List (Box 5)) :
      oddSlice (Mixed.slab (.omitOne i) A) 0 none = [] := by
    induction A with
    | nil => rfl
    | cons u t ih =>
      cases i using Fin.cases with
      | zero => exact ih
      | succ j =>
        rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> exact ih
  have ap (A B : List (Box 6)) : oddSlice (A++B) 0 none =
      oddSlice A 0 none ++ oddSlice B 0 none := by simp [oddSlice]
  simp only [Mixed.realCover,Mixed.completion,ap,noneLeft,List.append_nil]
  exact List.Perm.refl _

end Ternary.Surge
