import Ternary.IbisSupportInside

/-! Odd coverage guarantees a basis read from distinct occurrences. -/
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
theorem representatives (h : Incl X (shade L)) :
    ∃ A, Selection X L A ∧ Within X A ∧ A.Nodup ∧ A.length=dim X := by
  obtain ⟨A,p⟩ := IbisPoint.basis.mp (test h)
  exact ⟨A,p,info p⟩

theorem odd (h : ∀ p, tally L p%2=1) :
    ∃ A, Picks L A ∧ Free Even A ∧ Total Even A ∧ A.length=2^n := by
  have u : Incl (full n) (shade L) := by
    intro x _
    simp [shade,h]
  obtain ⟨A,p,f,t,a⟩ := IbisPoint.basis.mp (test u)
  have e : Supported (full n)=Even := by
    funext F
    exact propext ⟨And.left,fun q => ⟨q,by intro _ v; contradiction⟩⟩
  rw [e] at f t
  rw [IbisPoint.unconditioned] at a
  exact ⟨A,p,f,t,a⟩

theorem restrictive {H : Set n} (h : Incl H (shade L))
    (t : dim H=price L H) (e : 0<dim H) :
    (∃ x, TracePoint.pair x∈keep L H) ∧
    (∀ w, IbisPartition.marks (keep L H) w≤1) ∧ (∀ p, tally (keep L H) p≤1) := by
  rw [IbisSum.exactPrice] at t
  have a := IbisTilt.dimMono (IbisSum.localOdd h)
  have b := IbisProjection.bound (keep L H)
  have q : dim (shade (keep L H))=(keep L H).length := by omega
  have v : keep L H≠[] := by
    intro z
    rw [z] at t
    simp at t
    omega
  exact ⟨IbisProjection.hasPair q v,IbisPartition.sparse q,IbisPartition.partition q⟩

end Ternary.IbisSupport
