import Ternary.TwinstarMajorityDark

/-! Local measurements and lost suppliers jointly pay the remaining deficit. -/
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
theorem patch (p : Paired L) (h : Critical X L) (W : Set n) :
    2^n*(dim X+1+lost L X W)+loss L (off X W)≤
    2*debt L (off X W)+2^n*(2*localRank X W) := by
  have a := SkylitMeasure.slack p (off X W)
  have b := IbisTilt.dimMono (TwinstarMissing.left X W)
  have c := TwinstarRobust.mono (TwinstarMissing.left X W) L
  have d := TwinstarEdge.size h
  have e : dim X+1+lost L X W+price L (off X W)=
      2*dim (off X W)+2*localRank X W := by
    unfold localRank lost
    omega
  have q := congrArg (fun t => 2^n*t) e
  simp only [Nat.mul_add] at q ⊢
  omega

end Ternary.TwinstarMajority
