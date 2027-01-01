import Ternary.TwinstarPartTest

/-! No enclosed dark window gives two disjoint representative bases. -/
namespace Ternary.TwinstarDirect
open Cycle Lift
set_option maxHeartbeats 11900000
set_option maxRecDepth 11906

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
theorem twin (t : Demand L X 2) : Twin X L :=
  TwinstarPart.sufficient (fun _ p => SkylitMeasure.contact (SkylitDark.restrict t p))

theorem safe (h : Paired L) (s : Safe L X) : Twin X L :=
  twin (SkylitDark.paired h s)

theorem visible (h : Paired L) (v : Visible L X) : Twin X L :=
  safe h (SkylitDark.visible v)

end Ternary.TwinstarDirect
