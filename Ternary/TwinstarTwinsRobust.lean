import Ternary.TwinstarTwinsBoundary

/-! On a proper safe region arbitrary single deletion preserves both bases under connectivity. -/
namespace Ternary.TwinstarTwins
open Cycle Lift
set_option maxHeartbeats 11920000
set_option maxRecDepth 11926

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
open TraceList (Null Free Total)
open IbisSum (meets keep)
open IbisCases (Picks)
open IbisCarry (rest send)
open SkylitDark (Demand Safe)
open SkylitBound (Cross)
variable {A B C : List (Pt n)} {U : List (Pt (n+1))}
open TwinstarLayer (cylinder drop)
open TwinstarRaise (raiseBox raise)
open TwinstarPair (TwinTest)
open TwinstarTest (Routed)
open TwinstarPart (Twin)
open TwinstarLift (Reserve Stable)
theorem survives (h : Paired L) (s : Safe L X) (e : X x=false) (c : Connected L) :
    Stable X L 1 := by
  apply TwinstarLift.stable
  intro Y t v
  have q := SkylitDark.paired h (SkylitDark.subset s t)
  exact SkylitMeasure.strict q (c Y (live v) ⟨x,oldPoint t e⟩)

theorem exactCover (h : Double L) (s : Visible L X) (e : X x=false) (c : Connected L)
    (p : L.Perm (M++R)) (r : R.length≤1) : Twin X M :=
  survives (TernShift.even h) (SkylitDark.visible s) e c M R p r

end Ternary.TwinstarTwins
