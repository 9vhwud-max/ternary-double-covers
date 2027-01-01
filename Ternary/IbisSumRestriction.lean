import Ternary.IbisSumMeeting

/-! Restricting occurrences preserves the tally on the tested region. -/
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
theorem tallyEq (L : List (Box n)) (u : X x=true) :
    tally (keep L X) (TracePoint.point x)=tally L (TracePoint.point x) := by
  unfold keep
  induction L with
  | nil => rfl
  | cons g L ih =>
    rw [List.filter_cons]
    by_cases p : meets X g=true
    · rw [ite_eq_left p]
      simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
    rw [ite_eq_right p,ih]
    have m : hit g (TracePoint.point x)=0 := by
      rcases TracePoint.binary g (TracePoint.point x) with h|h
      · exact h
      exact False.elim (p (contact.mpr ⟨x,u,IbisBound.test.mpr h⟩))
    simp [tally,m]

theorem localOdd (u : Incl X (shade L)) : Incl X (shade (keep L X)) := by
  intro z h
  have a := u z h
  unfold shade at a ⊢
  rw [tallyEq L h]
  exact a

theorem count (u : Incl X (shade L)) : dim X≤price L X := by
  rw [exactPrice]
  exact Nat.le_trans (IbisTilt.dimMono (localOdd u)) (IbisProjection.bound _)

end Ternary.IbisSum
