import Ternary.IbisGainUnit

/-! Lack of robustness forces exactly one all-pair occurrence. -/
namespace Ternary.IbisGoal
open Cycle Lift
set_option maxHeartbeats 11220000
set_option maxRecDepth 11226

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
theorem forced (h : Incl X (shade L))
    (t : ¬Reserve X L 1) :
    ∃ p : Pt n, ∃ R, L.Perm (pair p::R) ∧ TraceStar.Loose R := by
  obtain ⟨A,R,v,w⟩ := TraceStar.separate L
  have e : A.length=1 := Classical.byContradiction fun q =>
    t (IbisGain.standard h v w q)
  cases A with
  | nil => contradiction
  | cons x A =>
    have a : A=[] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at e; omega)
    subst A
    exact ⟨x,R,v,w⟩

theorem tight (h : Incl X (shade L)) (e : dim X=L.length) (v : 0<dim X) :
    ∃ p : Pt n, ∃ R, L.Perm (pair p::R) ∧ TraceStar.Loose R := by
  apply forced h
  intro q
  have t := q X (IbisTilt.refl _) v
  have u : price L X≤L.length := IbisMasks.limited _ _
  omega

end Ternary.IbisGoal
