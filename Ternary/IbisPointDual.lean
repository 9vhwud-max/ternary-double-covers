import Ternary.IbisSharpThin

/-! The cut condition is precisely a support-dimension test. -/
namespace Ternary.IbisPoint
open Cycle Lift
set_option maxHeartbeats 11130000
set_option maxRecDepth 11136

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
noncomputable def price (L : List (Box n)) (X : Set n) := fee L (comp X)

def Test (X : Set n) (L : List (Box n)) :=
  ∀ Z, Incl Z X → dim Z≤price L Z

theorem flip (u : Incl X Y) : Incl (comp Y) (comp X) := by
  intro z a
  cases q : X z with
  | false => simp [comp,q]
  | true => simp [comp,u z q] at a

theorem dual : Gate (comp X) L (2^n) ↔ Test X L := by
  constructor
  · intro h Z u
    have p := h (comp Z) (flip u)
    unfold score at p
    unfold dim price
    omega
  intro t Y a
  have u := flip a
  rw [IbisSlice.compComp] at u
  have v := t _ u
  unfold dim price at v
  rw [IbisSlice.compComp] at v
  unfold score
  omega

end Ternary.IbisPoint
