import Ternary.IbisOrderIntersection

/-! Selecting new independent queries over a fixed tail. -/
namespace Ternary.IbisAugment
open Cycle Lift
set_option maxHeartbeats 10780000
set_option maxRecDepth 10786

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
theorem add (c : Free Even C) (D : List (Pt n)) :
    ∃ A, (∀ x∈A, x∈D) ∧ Free Even (A++C) ∧ TraceLone.Spans Even (A++C) D := by
  induction D with
  | nil => exact ⟨[],by simp,c,by intro _ _ _ x a; simp at a⟩
  | cons y D ih =>
    obtain ⟨A,s,v,r⟩ := ih
    by_cases q : ∃ f, Even f ∧ f y=true ∧ Null (A++C) f
    · refine ⟨y::A,?_,⟨q,v⟩,?_⟩
      · intro x m
        exact List.mem_cons.mpr ((List.mem_cons.mp m).imp id (s x))
      intro f p z x m
      rcases List.mem_cons.mp m with e|e
      · subst x; exact z y (by simp)
      exact r f p (fun i h => z i (List.mem_cons_of_mem _ h)) x e
    refine ⟨A,fun x m => List.mem_cons_of_mem _ (s x m),v,?_⟩
    intro f p z x m
    rcases List.mem_cons.mp m with t|t
    · subst x
      cases a : f y with
      | false => rfl
      | true => exact False.elim (q ⟨f,p,a,z⟩)
    exact r f p z x t

end Ternary.IbisAugment
