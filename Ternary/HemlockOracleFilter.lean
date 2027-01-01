import Ternary.HemlockScaleAppend

/-! Only occurrences touching the shortened support matter. -/
namespace Ternary.HemlockOracle
open Cycle Lift
set_option maxHeartbeats 12960000
set_option maxRecDepth 12966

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
open HemlockTight (Bound Tight Positive)
open HemlockCross (Good)
open HemlockBounds (Common)
open HemlockRead (dot)
open HemlockPair (silent)
open TracePoint (point)
open IbisBound (sig)
open IbisSlice (add)
open IbisWhole (shade)
open IbisPoint (price)
open IbisSum (keep meets)
open TernShift (Paired)
variable {L M R : List (Box n)} {b g : Box n}
open HemlockKern (code load)
open HemlockScale (Check)
theorem budget (u : Linear U) (L : List (Box n)) (A : List (Pt n)) (X : Set n) :
    deg U X ≤ L.length + deg (silent U (code L) A) X := by
  induction L with
  | nil => simp [HemlockScale.unaffected]
  | cons b L ih =>
    rw [HemlockScale.addBox,List.length_cons]
    have h := HemlockLinear.one (U:=silent U (code L) A) (φ:=fun F => dot A F (sig b))
      (HemlockPair.linear u _ _) (fun F G => HemlockRead.add A F G _) X
    omega

theorem filtered (t : onSet U X F) (A : List (Pt n)) (L : List (Box n)) :
    Check (keep L X) A F ↔ Check L A F := by
  constructor
  · intro r b e
    cases h : meets X b with
    | true => exact r _ (List.mem_filter.mpr ⟨e,h⟩)
    | false =>
      apply HemlockRead.apart
      intro z q
      cases a : sig b z with
      | false => rfl
      | true =>
        have m := IbisSum.contact.mpr (show ∃ y, X y=true ∧ sig b y=true from ⟨z,t.2 z q,a⟩)
        rw [m] at h; contradiction
  intro r _ e
  exact r _ (List.mem_filter.mp e).1

end Ternary.HemlockOracle
