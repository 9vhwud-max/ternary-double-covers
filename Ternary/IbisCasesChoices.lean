import Ternary.IbisCasesOne

/-! Representatives from distinct occurrences achieve the prescribed rank. -/
namespace Ternary.IbisCases
open Cycle Lift
set_option maxHeartbeats 11100000
set_option maxRecDepth 11106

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
inductive Picks : List (Box n) → List (Pt n) → Prop where
  | empty : Picks [] []
  | pass {g : Box n} {L : List (Box n)} {A : List (Pt n)} : Picks L A → Picks (g::L) A
  | choose {g : Box n} {L : List (Box n)} {A : List (Pt n)} {x : Pt n} : sig g x=true → Picks L A → Picks (g::L) (x::A)

noncomputable def scope : List (Pt n) → Set n
  | [] => IbisPrice.nil n
  | x::A => cup (site x) (scope A)

theorem mem : scope A x=true ↔ x∈A := by
  induction A with
  | nil => simp [scope,IbisPrice.nil]
  | cons y B ih => rw [scope,IbisOrder.test,atSite,ih,List.mem_cons]

theorem sufficient (h : Gate Y L d) : ∃ A, Picks L A ∧ d≤rank (cup Y (scope A)) := by
  induction L generalizing Y with
  | nil =>
    refine ⟨[],Picks.empty,?_⟩
    have u : d≤rank Y := h Y (IbisTilt.refl _)
    exact Nat.le_trans u (IbisOrder.left _ _)
  | cons g L ih =>
    rcases single h with v|⟨x,u,v⟩
    · obtain ⟨A,p,q⟩ := ih v
      exact ⟨A,Picks.pass p,q⟩
    obtain ⟨A,p,q⟩ := ih v
    rw [IbisOrder.assoc] at q
    exact ⟨x::A,Picks.choose u p,q⟩

end Ternary.IbisCases
