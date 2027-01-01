import Ternary.HemlockResidueCost

/-! Shortening a code at a prescribed point. -/
namespace Ternary.HemlockResidue
open Cycle Lift
set_option maxHeartbeats 12800000
set_option maxRecDepth 12806

open TraceLine (Pt Even)
open TraceList (Null Free Linear Total reduceAt)
open IbisRegion (Set rank Within points)
open IbisSlice (comp)
open IbisOrder (cup)
open IbisFour (dim Supported)
open IbisPrice (full)
open IbisTilt (Incl cap)
open IbisCases (site scope)
open TwinstarMissing (less off)
open TwinstarCode (deg onSet)
variable {n d i j : Nat} {x y : Pt n} {A B C : List (Pt n)}
variable {U V J : Set n → Prop} {X Y Z W F G : Set n}
open HemlockRate (rate)
open HemlockPoint (Reads)
theorem shorten (V : Set n → Prop) (x : Pt n) (X : Set n) :
    onSet (reduceAt V x) (comp X) = onSet V (comp (cup X (site x))) := by
  funext F
  apply propext
  constructor
  · rintro ⟨⟨p,u⟩,a⟩
    refine ⟨p,?_⟩
    intro z h
    have d : site x z=false := by
      cases t : site x z with
      | false => rfl
      | true =>
        rw [IbisCases.atSite.mp t,u] at h; contradiction
    simpa [comp,IbisOrder.cup,d] using a z h
  rintro ⟨p,a⟩
  refine ⟨⟨p,?_⟩,?_⟩
  · cases r : F x with
    | false => rfl
    | true =>
      have t := a x r
      simp [comp,IbisOrder.cup,IbisCases.atSite.mpr (show x=x from rfl)] at t
  intro z h
  have t := a z h
  simp [comp,IbisOrder.cup] at t
  simp [comp,t.1]

theorem size (v : Linear V) (x : Pt n) (X : Set n) :
    deg (reduceAt V x) (comp X) = deg V (comp (cup X (site x))) := by
  obtain ⟨A,p,q,a⟩ := TwinstarCode.exactSize (reduceAt V x) (comp X)
  rw [shorten] at p q
  rw [←a]
  exact Nat.le_antisymm (TwinstarField.upper v p) (TwinstarField.lower v q)

end Ternary.HemlockResidue
