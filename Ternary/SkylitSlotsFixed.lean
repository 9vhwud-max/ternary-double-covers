import Ternary.SkylitSlotsRows

/-! Dropping the three fixed-letter branches to the tail. -/
namespace Ternary.SkylitSlots
open Cycle Lift
set_option maxHeartbeats 11740000
set_option maxRecDepth 11746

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
theorem fixed (P : Set (n+1)) (s : Side) (g : Box n) (a : Fin 3) :
    marks (part P a) (part (sig (n:=n+1) (s,g)) a)=
    pick (fun b => marks (part P b) (sig g)) s a := by
  rw [IbisBound.split,pick]
  split
  · rfl
  · exact void _

theorem formula (P : Set (n+1)) (s : Side) (g : Box n) :
    marks P (sig (n:=n+1) (s,g))=fee (fun a => marks (part P a) (sig g)) s+
      marks (core P) (IbisThree.trace (sig (n:=n+1) (s,g))) := by
  rw [head,fixed,fixed,fixed]
  rfl

end Ternary.SkylitSlots
