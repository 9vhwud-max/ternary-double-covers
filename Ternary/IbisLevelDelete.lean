import Ternary.IbisLevelSlack

/-! The same numerical slack permits arbitrary deletions before a choice. -/
namespace Ternary.IbisLevel
open Cycle Lift
set_option maxHeartbeats 11190000
set_option maxRecDepth 11196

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
theorem test (q : Reserve X L d) (p : L.Perm (M++D)) (e : D.length≤d) : Test X M := by
  intro Y u
  by_cases a : 0<dim Y
  · have v := q Y u a
    rw [IbisContract.contact p] at v
    have c : price D Y≤D.length := IbisMasks.limited _ _
    omega
  omega

theorem repair (q : Reserve X L d) (p : L.Perm (M++D)) (e : D.length≤d) :
    ∃ A, Selection X M A ∧ Within X A ∧ A.Nodup := by
  obtain ⟨A,v⟩ := IbisPoint.basis.mp (test q p e)
  have t := IbisSupport.info v
  exact ⟨A,v,t.1,t.2.1⟩

theorem robust (h : Incl X (shade L)) (p : L.Perm (M++R))
    (v : Inevitable X R) (u : L.Perm (Q++D))
    (z : D.length+weight R/2^n≤R.length) :
    ∃ A, Selection X Q A ∧ Within X A ∧ A.Nodup :=
  repair (gain h p v z) u (Nat.le_refl _)

end Ternary.IbisLevel
