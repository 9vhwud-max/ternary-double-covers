import Ternary.NerineSplitChoose

/-! Both branches have unchanged residual balance. -/
namespace Ternary.NerineSplit
open Cycle Lift
set_option maxHeartbeats 20910000
set_option maxRecDepth 20916

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent
open NerineRegion
open NerineBudget
open NerineSift
open NerineBalance
open NerineChild
theorem select_false (p : α → Bool) :
    selectBit p false = (fun z => !p z) := by
  funext a
  unfold selectBit
  cases p a <;> rfl

theorem both (h : Fair X (p::P)) (b : Bool) :
    2*(X.filter (selectBit p b)).length=X.length ∧
    Fair (X.filter (selectBit p b)) P := by
  cases b
  · rw [select_false]
    exact ⟨half (flip h),remain (flip h)⟩
  · rw [select_true]
    exact ⟨half h,remain h⟩

end Ternary.NerineSplit
