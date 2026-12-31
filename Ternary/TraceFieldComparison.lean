import Ternary.TraceFieldLoss

/-! A determining list is no shorter than a triangular list. -/
namespace Ternary.TraceField
open Cycle Lift
set_option maxHeartbeats 10350000
set_option maxRecDepth 10356

variable {α : Type} {U V : (α → Bool) → Prop} {B D : List α} {x y : α}
variable {f g : α → Bool}
open TraceList (Null Total Free Linear reduceAt)
theorem compare (u : Linear U) (v : Free U B) (t : Total U D) :
    B.length≤D.length := by
  induction D generalizing U B with
  | nil =>
    cases B with
    | nil => exact Nat.le_refl _
    | cons y B =>
      obtain ⟨⟨f,p,q,_⟩,_⟩ := v
      have e := t f p (by intro _ a; simp at a) y
      rw [e] at q
      contradiction
  | cons x D ih =>
    obtain ⟨B',p,_,s⟩ := loss u v x
    have k := ih (TraceList.reduced u x) p (TraceList.smaller t)
    exact Nat.le_trans s (Nat.succ_le_succ k)

theorem same (u : Linear U) (h : Free U B) (t : Total U B)
    (v : Free U D) (m : Total U D) : B.length=D.length :=
  Nat.le_antisymm (compare u h m) (compare u v t)

end Ternary.TraceField
