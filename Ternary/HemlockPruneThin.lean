import Ternary.HemlockMeasureSize

/-! Greedy restriction in original order. -/
namespace Ternary.HemlockPrune
open Cycle Lift
set_option maxHeartbeats 12870000
set_option maxRecDepth 12876

open TraceLine (Pt Even)
open TraceList (Null Free Linear Total reduceAt)
open IbisRegion (Set rank Within points)
open IbisSlice (comp)
open IbisOrder (cup)
open IbisFour (dim Supported)
open IbisPrice (full)
open IbisTilt (Incl cap)
open IbisCases (site scope)
open TwinstarMissing (less off)
open TwinstarCode (deg onSet)
variable {n d i j : Nat} {x y : Pt n} {A B C : List (Pt n)}
variable {U V J : Set n → Prop} {X Y Z W F G : Set n}
open HemlockRate (rate)
open HemlockPoint (Reads)
open HemlockTight (Bound Tight Positive)
open HemlockCross (Good)
theorem cut (U : (Pt n → Bool) → Prop) (B : List (Pt n)) :
    ∃ D, Free U D ∧ D.Sublist B ∧ TraceLone.Spans U D B := by
  induction B with
  | nil => exact ⟨[],True.intro,List.Sublist.refl _,fun _ _ m => m⟩
  | cons y B ih =>
    obtain ⟨D,u,h,t⟩ := ih
    by_cases v : ∃ f, U f ∧ f y=true ∧ Null D f
    · refine ⟨y::D,⟨v,u⟩,List.Sublist.cons_cons y h,?_⟩
      intro f p g x a
      rcases List.mem_cons.mp a with e|e
      · exact g x (List.mem_cons.mpr (Or.inl e))
      exact t f p (fun i m => g i (List.mem_cons_of_mem _ m)) x e
    refine ⟨D,u,List.Sublist.cons y h,?_⟩
    intro f p g x a
    rcases List.mem_cons.mp a with e|e
    · subst x
      cases j : f y with
      | false => rfl
      | true => exact False.elim (v ⟨f,p,j,g⟩)
    exact t f p g x e

end Ternary.HemlockPrune
