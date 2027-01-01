import Ternary.SkylitSideDemand

/-! Paying for each dark window only if it is wholly contained. -/
namespace Ternary.SkylitScale
open Cycle Lift
set_option maxHeartbeats 11770000
set_option maxRecDepth 11776

open TraceLine (Pt Even)
open TraceShell (grow)
open TracePoint (point)
open IbisRegion (Set rank)
open IbisSlice (comp)
open IbisOrder (cup)
open IbisLift (part)
open IbisSettle (Win read)
open IbisWindow (windows)
open IbisFour (dim Supported)
open IbisBound (sig)
open IbisTilt (Incl cap)
open IbisPrice (full)
open IbisPoint (price Selection Test)
open TernShift (Dark Paired Visible)
open TernPhase (bit)
variable {n r : Nat} {x : Pt n} {a b c : Fin 3}
variable {X Y Z : Set n} {P Q : Set (n+1)} {g : Box n}
variable {L M R : List (Box n)} {w : Win n}
open SkylitCore (core)
open SkylitSum (enclosed through)
open SkylitRegion (mass)
open SkylitDark (Safe Demand debt)
open SkylitInside (total)
open SkylitPoint (volume)
open SkylitMass (share unit fee pick)
open SkylitSlots (marks)
open SkylitSide (budget outlay)
theorem pointwise (p : Paired L) (X : Set n) (w : Win n) :
    2*bit (enclosed X w)≤bit (enclosed X w)*TernMeasure.count L w+
      2*(if enclosed X w && (TernMeasure.count L w == 0) then 1 else 0) := by
  cases enclosed X w with
  | false => simp [bit]
  | true =>
    have a := TernMeasure.even p w
    by_cases e : TernMeasure.count L w=0
    · simp [bit,e]
    simp [bit,e]
    omega

theorem payment (p : Paired L) (X : Set n) :
    2*mass X≤outlay L X+2*debt L X := by
  rw [←SkylitInside.counted,←SkylitInside.scale,outlay,debt,←SkylitInside.scale,
      ←SkylitInside.add]
  exact SkylitInside.mono (pointwise p X)

end Ternary.SkylitScale
