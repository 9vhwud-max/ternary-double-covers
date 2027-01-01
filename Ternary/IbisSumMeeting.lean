import Ternary.IbisPointBasis

/-! The complementary price counts exactly boxes meeting the support. -/
namespace Ternary.IbisSum
open Cycle Lift
set_option maxHeartbeats 11140000
set_option maxRecDepth 11146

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
open IbisPoint (price Test Selection)
def meets (X : Set n) (g : Box n) := (IbisRegion.points X).any (sig g)

def keep (L : List (Box n)) (X : Set n) := L.filter (meets X)

theorem contact : meets X g=true ↔ ∃ x, X x=true ∧ sig g x=true := by
  simp [meets,List.any_eq_true,IbisRegion.mem]

theorem miss : meets X g=false ↔ Incl (sig g) (comp X) := by
  constructor
  · intro h x a
    cases t : X x with
    | false => simp [comp,t]
    | true =>
      have e := contact.mpr ⟨x,t,a⟩
      rw [h] at e; contradiction
  intro h
  cases u : meets X g with
  | false => rfl
  | true =>
    obtain ⟨x,t,v⟩ := contact.mp u
    have e := h x v
    simp [comp,t] at e

theorem exactPrice (L : List (Box n)) (X : Set n) : price L X=(keep L X).length := by
  unfold price keep
  induction L with
  | nil => rfl
  | cons g L ih =>
    rw [IbisMasks.cons,ih,List.filter_cons]
    cases t : meets X g with
    | false => simp [IbisMasks.waived (miss.mp t)]
    | true =>
      have e : ¬Incl (sig g) (comp X) := by
        intro z
        have a := miss.mpr z
        rw [t] at a; contradiction
      simp [IbisMasks.paid e,Nat.add_comm]

end Ternary.IbisSum
