import Ternary.TraceListRestrict

/-! One tested bit removes at most one independent observation. -/
namespace Ternary.TraceField
open Cycle Lift
set_option maxHeartbeats 10350000
set_option maxRecDepth 10356

variable {α : Type} {U V : (α → Bool) → Prop} {B D : List α} {x y : α}
variable {f g : α → Bool}
open TraceList (Null Total Free Linear reduceAt)
theorem loss (u : Linear U) (v : Free U B) (x : α) :
    ∃ D, Free (reduceAt U x) D ∧ (∀ z∈D, z∈B) ∧ B.length≤D.length+1 := by
  induction B with
  | nil => exact ⟨[],True.intro,by simp,Nat.zero_le _⟩
  | cons y B ih =>
    obtain ⟨⟨f,p,s,h⟩,q⟩ := v
    cases e : f x with
    | true => exact ⟨B,TraceList.cut u q p e h,fun _ a => List.mem_cons_of_mem _ a,Nat.le_refl _⟩
    | false =>
      obtain ⟨D,m,k,j⟩ := ih q
      refine ⟨y::D,⟨⟨f,⟨p,e⟩,s,fun z a => h z (k z a)⟩,m⟩,?_,Nat.succ_le_succ j⟩
      intro z a
      exact List.mem_cons.mpr ((List.mem_cons.mp a).imp id (k z))

end Ternary.TraceField
