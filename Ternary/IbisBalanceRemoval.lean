import Ternary.IbisLevelDelete

/-! Choose an arbitrary allowed number of charged occurrences. -/
namespace Ternary.IbisBalance
open Cycle Lift
set_option maxHeartbeats 11200000
set_option maxRecDepth 11206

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
open IbisSum (meets keep)
open IbisContract (weight)
open TracePoint (pair point)
variable {R Q D : List (Box n)}
open IbisTotal (Inevitable)
open IbisLevel (Reserve)
theorem split (L : List (Box n)) (Y : Set n) : ∃ Q, L.Perm (keep L Y++Q) := by
  induction L with
  | nil => exact ⟨[],.refl _⟩
  | cons g L ih =>
    obtain ⟨Q,p⟩ := ih
    unfold keep at p ⊢
    rw [List.filter_cons]
    split
    · exact ⟨Q,p.cons g⟩
    exact ⟨g::Q,(p.cons g).trans List.perm_middle.symm⟩

theorem choose (L : List (Box n)) (Y : Set n) (d : Nat) :
    ∃ Q D, L.Perm (Q++D) ∧ D.length=min d (price L Y) ∧ price D Y=D.length := by
  obtain ⟨R,p⟩ := split L Y
  let S := keep L Y
  let D := S.take d
  let Q := S.drop d++R
  have v : L.Perm (D++Q) := by
    unfold D Q S
    rw [←List.append_assoc,List.take_append_drop]
    exact p
  refine ⟨Q,D,v.trans List.perm_append_comm,?_,?_⟩
  · rw [IbisSum.exactPrice,List.length_take]
  rw [IbisSum.exactPrice]
  have h : keep D Y=D := by
    apply List.filter_eq_self.mpr
    intro g s
    have j : g∈S := List.mem_of_mem_take s
    exact (List.mem_filter.mp j).2
  rw [h]

end Ternary.IbisBalance
