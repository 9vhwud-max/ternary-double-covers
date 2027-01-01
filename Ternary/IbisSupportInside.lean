import Ternary.IbisSumRestriction

/-! All free representatives lie in the intended support. -/
namespace Ternary.IbisSupport
open Cycle Lift
set_option maxHeartbeats 11150000
set_option maxRecDepth 11156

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
theorem within (p : Free (Supported X) A) : Within X A := by
  induction A with
  | nil => intro _ v; contradiction
  | cons x A ih =>
    intro z m
    rcases List.mem_cons.mp m with rfl|t
    · obtain ⟨F,u,e,_⟩ := p.1
      cases q : X z with
      | true => rfl
      | false =>
        have v := u.2 z (by simp [comp,q])
        rw [e] at v; contradiction
    exact ih p.2 z t

theorem info (h : Selection X L A) :
    Within X A ∧ A.Nodup ∧ A.length=dim X := by
  exact ⟨within h.2.1,TraceLone.nodup h.2.1,h.2.2.2⟩

theorem test (h : Incl X (shade L)) : Test X L :=
  fun _ p => IbisSum.count (IbisTilt.trans p h)

end Ternary.IbisSupport
