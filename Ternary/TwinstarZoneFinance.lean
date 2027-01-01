import Ternary.TwinstarZoneErase

/-! Lifting the erased contact test to the projected code. -/
namespace Ternary.TwinstarZone
open Cycle Lift
set_option maxHeartbeats 12160000
set_option maxRecDepth 12166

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
theorem finance (s : Supported X F) (a : F x=true) (q : Pays L X F) :
    Price Even F X (keep L X) := by
  intro Y t
  have u := q (cup F Y) (IbisTilt.join (TwinstarFace.inside s) t)
  have v : Incl (off (cup F Y) F) Y := by
    intro y e
    obtain ⟨b,c⟩ := TwinstarMissing.mem.mp e
    rcases IbisOrder.test.mp b with z|z
    · rw [c] at z; contradiction
    exact z
  have h := TwinstarRobust.mono v L
  rw [TwinstarGraph.paid t,TwinstarCode.usual,TwinstarCode.usual,TwinstarFace.single s.1 a]
  omega

end Ternary.TwinstarZone
