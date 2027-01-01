import Ternary.SkylitScaleDark

/-! Local support cost with the exact number of dark windows left over. -/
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
theorem support (p : Paired L) (X : Set n) :
    2^n*(2*dim X)≤budget L X+2*debt L X := by
  have a := payment p X
  have b := SkylitRegion.lower X
  have c := SkylitSide.inside L X
  rw [Nat.mul_left_comm]
  omega

theorem avoided (p : Paired L) (Y : Set n) :
    2*(2^n*2^n)≤budget L (comp Y)+2*debt L (comp Y)+2^n*(2*rank Y) := by
  have a := support p (comp Y)
  have b := IbisFour.balance (comp Y)
  rw [IbisSlice.compComp] at b
  have u := congrArg (fun k => 2^n*(2*k)) b
  simp only [Nat.mul_add] at u
  rw [Nat.mul_left_comm (2^n) 2 (2^n)] at u
  omega

end Ternary.SkylitScale
