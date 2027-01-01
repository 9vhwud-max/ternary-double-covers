import Ternary.IbisSharpDetermine

/-! Thinning a choice preserves the distinct occurrence constraint. -/
namespace Ternary.IbisSharp
open Cycle Lift
set_option maxHeartbeats 11120000
set_option maxRecDepth 11126

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
open IbisSlice (comp)
open IbisPrice (full)
open IbisFour (dim Supported)
open IbisBound (sig)
open IbisWhole (shade)
variable {n d : Nat} {x y : Pt n} {A B : List (Pt n)}
variable {X Y Z W U : Set n} {g : Box n} {L M : List (Box n)}
open IbisTilt (Incl cap)
open IbisMasks (mask fee score)
open IbisCriterion (Gate Bad)
open IbisCases (site scope Picks)
theorem prune (p : Picks L A) (U : Set n → Prop) :
    ∃ B, Picks L B ∧ Free U B ∧ TraceLone.Spans U B A := by
  induction p with
  | empty => exact ⟨[],Picks.empty,True.intro,fun _ _ h => h⟩
  | pass _ ih =>
    obtain ⟨B,u,f,v⟩ := ih
    exact ⟨B,Picks.pass u,f,v⟩
  | @choose g L A x h _ ih =>
    obtain ⟨B,u,f,v⟩ := ih
    by_cases e : ∃ F, U F ∧ F x=true ∧ Null B F
    · refine ⟨x::B,Picks.choose h u,⟨e,f⟩,?_⟩
      intro F l z y t
      rcases List.mem_cons.mp t with rfl|k
      · exact z y (by simp)
      exact v F l (fun a b => z a (List.mem_cons_of_mem x b)) y k
    refine ⟨B,Picks.pass u,f,?_⟩
    intro F l z y t
    rcases List.mem_cons.mp t with rfl|k
    · cases j : F y with
      | false => rfl
      | true => exact False.elim (e ⟨F,l,j,z⟩)
    exact v F l z y k

theorem thin (p : Picks L A) (t : Total (Supported X) A) :
    ∃ B, Picks L B ∧ Free (Supported X) B ∧ Total (Supported X) B ∧ B.length=dim X := by
  obtain ⟨B,q,f,v⟩ := prune p (Supported X)
  have u : Total (Supported X) B := fun F h z => t F h (v F h z)
  obtain ⟨C,a,b,c⟩ := IbisFour.basis X
  exact ⟨B,q,f,u,(TraceField.same (linear X) f u a b).trans c⟩

end Ternary.IbisSharp
