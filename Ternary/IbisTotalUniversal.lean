import Ternary.IbisMixtureSupplement

/-! An all-pair box meets every region supporting a nonzero even field. -/
namespace Ternary.IbisTotal
open Cycle Lift
set_option maxHeartbeats 11180000
set_option maxRecDepth 11186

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
theorem inevitability (h : 0<dim X) (p : Pt n) : meets X (pair p)=true := by
  have e : rank (comp X)<2^n := by unfold dim at h; omega
  obtain ⟨F,u,v,x,t⟩ := IbisPrice.short e
  have k := TraceSplit.present (TraceCross.left p p p)
  obtain ⟨z,a,b⟩ := TraceMeet.intersect u (TraceSplit.even p) t k
  apply IbisSum.contact.mpr
  refine ⟨z,?_,IbisBound.pairTest.mpr ?_⟩
  · cases q : X z with
    | true => rfl
    | false =>
      have s := v z (by simp [comp,q])
      rw [a] at s; contradiction
  apply Classical.byContradiction
  intro j
  rw [TraceSplit.vacant j] at b
  contradiction

def Inevitable (X : Set n) (R : List (Box n)) :=
  ∀ Y, Incl Y X → 0<dim Y → ∀ b∈R, meets Y b=true

theorem universal (X : Set n) (A : List (Pt n)) : Inevitable X (A.map pair) := by
  intro Y _ h b u
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp u
  exact inevitability h p

end Ternary.IbisTotal
