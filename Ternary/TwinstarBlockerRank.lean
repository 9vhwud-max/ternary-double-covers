import Ternary.TwinstarBlockerEscape

/-! Every blocker needs strictly more than half the corrected dimension. -/
namespace Ternary.TwinstarBlocker
open Cycle Lift
set_option maxHeartbeats 12220000
set_option maxRecDepth 12226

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
theorem necessary (p : Paired L) (h : Critical X L)
    (s : Safe L (off X W)) : dim X+lost L X W<2*localRank X W := by
  apply Nat.lt_of_not_le
  intro v
  obtain ⟨w,d,j⟩ := avoid p h v
  exact s w ((SkylitSum.inside _ _).mpr j) d

theorem readings (p : Paired L) (h : Critical X L)
    (s : Safe L (off X W)) (t : Predicted X W A) :
    dim X+lost L X W<2*A.length := by
  have a := necessary p h s
  have b := TwinstarRankOne.charge t
  omega

theorem outside (p : Paired L) (h : Critical X L)
    (s : Safe L (off X W)) : dim X+lost L X W<2*rank W := by
  have a := necessary p h s
  have b := TwinstarRobust.localBound X W
  omega

end Ternary.TwinstarBlocker
