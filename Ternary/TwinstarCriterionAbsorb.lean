import Ternary.TwinstarBoundaryEquivalent

/-! Two successive erasures are one union erasure. -/
namespace Ternary.TwinstarCriterion
open Cycle Lift
set_option maxHeartbeats 12180000
set_option maxRecDepth 12186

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
theorem twice (X W F : Set n) : off (off X W) F=off X (cup W F) := by
  funext x
  simp only [off,IbisTilt.cap,comp,cup]
  cases X x <;> cases W x <;> cases F x <;> rfl

theorem restored (t : Incl Y X) : off X (comp Y)=Y := by
  funext x
  cases h : Y x with
  | true => simp [off,IbisTilt.cap,comp,h,t x h]
  | false => simp [off,IbisTilt.cap,comp,h]

theorem test (h : Critical X L) (W F : Set n) :
    lost L X (cup W F)≤localRank X W ↔
    dim (off X W)≤price L (off (off X W) F)+1 := by
  rw [twice]
  have a := TwinstarEdge.size h
  have b := IbisTilt.dimMono (TwinstarMissing.left X W)
  unfold lost localRank
  omega

end Ternary.TwinstarCriterion
