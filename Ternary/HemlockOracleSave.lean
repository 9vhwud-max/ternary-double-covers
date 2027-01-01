import Ternary.HemlockOracleFilter

/-! The doubled incidence relation saves a test. -/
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
theorem skip (s : ∀ z, X z=true → shade (b::L) z=false)
    (p : Incl F X) (q : Check L A F) : Check (b::L) A F := by
  have t := HemlockRead.apart (G:=shade (b::L)) A (F:=F) (fun z h => s z (p z h))
  rw [IbisWhole.cons] at t
  unfold add at t
  rw [HemlockRead.right,HemlockScale.extendsTo q (HemlockKern.entire L)] at t
  intro g e
  rcases List.mem_cons.mp e with rfl|k
  · simpa using t
  exact q _ k

theorem cover (h : Double L) (X : Set n) :
    ∀ z, X z=true → shade (keep L X) z=false := by
  intro z t
  simp [shade,IbisSum.tallyEq L t,h (point z)]

end Ternary.HemlockOracle
