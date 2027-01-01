import Ternary.SkylitMeasureStrict

/-! Dark windows disjoint from arbitrary regions, retaining actual losses. -/
namespace Ternary.SkylitRate
open Cycle Lift
set_option maxHeartbeats 11800000
set_option maxRecDepth 11806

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
theorem bound (p : Paired L) (Y : Set n) :
    2*(2^n*2^n)+loss L (comp Y)≤
    2^n*(price L (comp Y)+2*rank Y)+2*debt L (comp Y) := by
  have a := SkylitScale.avoided p Y
  have b := SkylitBound.balance L (comp Y)
  rw [Nat.mul_add]
  omega

theorem coarse (p : Paired L) (Y : Set n) :
    2*(2^n*2^n)≤2^n*(L.length+2*rank Y)+2*debt L (comp Y) := by
  have u := bound p Y
  have e : price L (comp Y)≤L.length := IbisMasks.limited _ _
  have t := Nat.mul_le_mul_left (2^n) (Nat.add_le_add e (Nat.le_refl (2*rank Y)))
  omega

end Ternary.SkylitRate
