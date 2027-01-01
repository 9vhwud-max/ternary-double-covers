import Ternary.TwinstarImageRestrict

/-! Lift independent projected readings and prepend the hidden basis. -/
namespace Ternary.TwinstarSplit
open Cycle Lift
set_option maxHeartbeats 12120000
set_option maxRecDepth 12126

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
theorem back (p : Free (onSet (project V Y) Z) A) :
    Free (onSet V (cup Y Z)) A := by
  induction A with
  | nil => exact True.intro
  | cons x A ih =>
    obtain ⟨⟨F,u,v,t⟩,s⟩ := p
    obtain ⟨G,q,rfl⟩ := TwinstarImage.lift u
    refine ⟨⟨G,q,(TwinstarMissing.mem.mp v).1,?_⟩,ih s⟩
    intro y a
    have b := (TwinstarMissing.mem.mp (TwinstarImage.within s y a)).2
    rw [←TwinstarImage.erase G Y b]
    exact t y a

theorem independent (p : Free (onSet (project V Y) Z) A) (b : Free (onSet V Y) B) :
    Free (onSet V (cup Y Z)) (B++A) := by
  induction B with
  | nil => exact back p
  | cons x B ih =>
    obtain ⟨⟨F,u,v,t⟩,s⟩ := b
    refine ⟨⟨F,TwinstarCode.mono (IbisTilt.left _ _) u,v,TraceLone.append t ?_⟩,ih s⟩
    intro y a
    exact TwinstarField.vanish u (TwinstarMissing.mem.mp (TwinstarImage.within p y a)).2

end Ternary.TwinstarSplit
