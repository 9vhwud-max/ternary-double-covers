import Ternary.TraceFieldComparison

/-! Greedy compression of a finite observation list. -/
namespace Ternary.TraceLone
open Cycle Lift
set_option maxHeartbeats 10360000
set_option maxRecDepth 10366

variable {α : Type} {U V : (α → Bool) → Prop} {B D : List α} {x y : α}
variable {f g : α → Bool}
open TraceList (Null Total Free Linear reduceAt)
def Spans (U : (α → Bool) → Prop) (D B : List α) :=
  ∀ f, U f → Null D f → Null B f

theorem prune (U : (α → Bool) → Prop) (B : List α) :
    ∃ D, Free U D ∧ (∀ x∈D, x∈B) ∧ Spans U D B := by
  induction B with
  | nil => exact ⟨[],True.intro,by simp,fun _ _ m => m⟩
  | cons y B ih =>
    obtain ⟨D,u,h,t⟩ := ih
    by_cases v : ∃ f, U f ∧ f y=true ∧ Null D f
    · refine ⟨y::D,⟨v,u⟩,?_,?_⟩
      · intro x l
        exact List.mem_cons.mpr ((List.mem_cons.mp l).imp id (h x))
      intro f p g x a
      rcases List.mem_cons.mp a with e|e
      · exact g x (List.mem_cons.mpr (Or.inl e))
      exact t f p (fun i m => g i (List.mem_cons_of_mem _ m)) x e
    refine ⟨D,u,fun x l => List.mem_cons_of_mem _ (h x l),?_⟩
    intro f p g x a
    rcases List.mem_cons.mp a with e|e
    · subst x
      cases j : f y with
      | false => rfl
      | true => exact False.elim (v ⟨f,p,j,g⟩)
    exact t f p g x e

end Ternary.TraceLone
