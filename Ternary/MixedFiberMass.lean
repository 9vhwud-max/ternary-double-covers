import Ternary.MixedFiberData
namespace Ternary.Active.Refine.Foot.Mixed
open Chart Lower SupportCode
attribute [local instance] eachCut

set_option maxHeartbeats 3000000 in
theorem count_eq : count B = fast := by
  funext x
  refine every (fun x => count B x = fast x) ?_ x
  decide +kernel

theorem zero_or_two (x : Window 5) : count B x = 0 ∨ count B x = 2 := by
  rw [count_eq,fast,mask]
  cases P x <;> decide

set_option maxHeartbeats 2000000 in
theorem nesting (x : Window 5) : mask P x ≤ mask E x ∧ mask E x ≤ mask U x := by
  refine every (fun x => mask P x ≤ mask E x ∧ mask E x ≤ mask U x) ?_ x
  decide +kernel

theorem subtotal_preserved {Q : Window 5 → Bool} (h : ∀ x, mask P x ≤ mask Q x) :
    subtotal (mask Q) (count B) = 2 * census 1 1 (mask P) := by
  rw [count_eq,subtotal,←census_mul]
  apply congrArg (census 1 1)
  funext x
  have e := h x
  unfold fast mask at *
  cases hp : P x <;> cases hq : Q x <;> simp [hp,hq] at *

set_option maxHeartbeats 2000000 in
theorem totals : census 1 1 (mask P) = 240 ∧ census 1 1 (mask U) = 492 ∧
    census 1 1 (mask E) = 481 := by
  decide +kernel

theorem massU : subtotal (mask U) (count B) = 480 := by
  rw [subtotal_preserved (fun x => Nat.le_trans (nesting x).1 (nesting x).2),totals.1]

theorem massE : subtotal (mask E) (count B) = 480 := by
  rw [subtotal_preserved (fun x => (nesting x).1),totals.1]

end Ternary.Active.Refine.Foot.Mixed
