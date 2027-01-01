import Ternary.IbisBalanceRemoval

/-! Exact robustness under adversarial deletion. -/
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
theorem sharp :
    Reserve X L d ↔ ∀ Q D, L.Perm (Q++D) → D.length≤d → ∃ A, Selection X Q A := by
  constructor
  · intro q Q D p u
    exact IbisPoint.basis.mp (IbisLevel.test q p u)
  intro h Y t v
  obtain ⟨Q,D,p,w,z⟩ := choose L Y d
  obtain ⟨A,a⟩ := h Q D p (by omega)
  have r := IbisPoint.basis.mpr ⟨A,a⟩ Y t
  have c := IbisContract.contact p Y
  omega

theorem lost (u : Incl Y X) (t : 0<dim Y) (f : price L Y<dim Y+d) :
    ∃ Q D, L.Perm (Q++D) ∧ D.length≤d ∧ ¬∃ A, Selection X Q A := by
  obtain ⟨Q,D,p,w,z⟩ := choose L Y d
  refine ⟨Q,D,p,by omega,?_⟩
  intro h
  have r := IbisPoint.basis.mpr h Y u
  have c := IbisContract.contact p Y
  omega

end Ternary.IbisBalance
