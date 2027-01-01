import Ternary.SkylitBoundCut

/-! Charging the local loss before rounding to an integral occurrence count. -/
namespace Ternary.SkylitMeasure
open Cycle Lift
set_option maxHeartbeats 11790000
set_option maxRecDepth 11796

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
open SkylitBound (loss Cross)
theorem sharp (h : Demand L X r) :
    2^n*(r*dim X)+loss L X≤2^n*price L X := by
  have e := SkylitSide.dimension h
  rw [←SkylitBound.balance]
  omega

theorem slack (p : Paired L) (X : Set n) :
    2^n*(2*dim X)+loss L X≤2^n*price L X+2*debt L X := by
  have e := SkylitScale.support p X
  rw [←SkylitBound.balance]
  omega

theorem contact (h : Demand L X r) :
    r*dim X≤price L X := by
  have e := sharp h
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^n from Nat.pow_pos (by decide))
  omega

end Ternary.SkylitMeasure
