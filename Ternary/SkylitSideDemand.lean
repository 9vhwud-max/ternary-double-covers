import Ternary.SkylitSideExchange

/-! An arbitrary local mark lower bound implies a weighted dimension estimate. -/
namespace Ternary.SkylitSide
open Cycle Lift
set_option maxHeartbeats 11760000
set_option maxRecDepth 11766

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
theorem pay (h : Demand L X r) : r*mass X≤outlay L X := by
  rw [←SkylitInside.counted,←SkylitInside.scale,outlay]
  apply SkylitInside.mono
  intro w
  cases q : enclosed X w with
  | false => simp [bit]
  | true => simpa [bit] using h w q

theorem dimension (h : Demand L X r) :
    2^n*(r*dim X)≤budget L X := by
  rw [Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (SkylitRegion.lower _))
    (Nat.le_trans (pay h) (inside _ _))

end Ternary.SkylitSide
