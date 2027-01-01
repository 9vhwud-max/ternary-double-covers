import Ternary.TwinstarAssignSeparate

/-! More than half the enclosed windows must be dark. -/
namespace Ternary.TwinstarMajority
open Cycle Lift
set_option maxHeartbeats 12210000
set_option maxRecDepth 12216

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
open IbisCases (site scope)
open IbisRegion (Within points)
variable {W : Set n} {y : Pt n} {d : Nat}
open TwinstarMissing (less off Critical)
open TwinstarRobust (localRank lost)
open TwinstarGraph (Every Rooted)
open TraceList (Linear)
variable {V J : Set n → Prop} {F G : Set n}
open TwinstarCode (deg onSet)
open TwinstarExtend (Fits Short)
variable {φ : Set n → Bool}
open TwinstarOracle (LinearCheck Active kernel)
open TwinstarKernel (Hole)
open TwinstarImage (project)
open TwinstarPairing (Price)
open TwinstarZone (Pays)
open SkylitBound (loss)
open SkylitRegion (mass)
open SkylitDark (debt)
open SkylitSum (through)
open TwinstarRankOne (Predicted)
theorem account (p : Paired L) (Y : Set n) :
    2*mass Y+loss L Y≤2^n*price L Y+2*debt L Y := by
  have a := SkylitScale.payment p Y
  have b := SkylitSide.inside L Y
  have c := SkylitBound.balance L Y
  omega

theorem pressure (p : Paired L) (h : Critical X L) :
    mass X+2^n+loss L X≤2*debt L X := by
  have a := account p X
  have b := SkylitRegion.lower X
  rw [TwinstarEdge.size h,Nat.mul_add,Nat.mul_one] at b
  omega

theorem majority (p : Paired L) (h : Critical X L) :
    mass X<2*debt L X := by
  have a := pressure p h
  have b : 0<2^n := Nat.pow_pos (by decide)
  omega

end Ternary.TwinstarMajority
