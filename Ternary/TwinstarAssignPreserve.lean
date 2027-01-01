import Ternary.TwinstarRankOneShield

/-! All suppliers survive erasure of any admissible hole. -/
namespace Ternary.TwinstarAssign
open Cycle Lift
set_option maxHeartbeats 12200000
set_option maxRecDepth 12206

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
theorem survives (h : Critical X L) (p : Hole L X F) :
    keep L (off X F)=keep L X := by
  have t := TwinstarZone.necessary p X (IbisTilt.refl _)
  have r := TwinstarRobust.mono (TwinstarMissing.left X F) L
  have d := TwinstarEdge.size h
  have v : price L (off X F)=price L X := by omega
  rw [IbisSum.exactPrice,IbisSum.exactPrice,
    ←TwinstarRobust.saved (TwinstarMissing.left X F)] at v
  rw [←TwinstarRobust.saved (TwinstarMissing.left X F)]
  exact List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp v)

theorem accessible (h : Critical X L) (a : X x=true) :
    ∃ F, Hole L X F ∧ F x=true := by
  obtain ⟨A,_,p,_⟩ := TwinstarGraph.rooted h a
  obtain ⟨⟨G,u,t,_⟩,_⟩ := p
  exact TwinstarKernel.realize h (φ:=fun f => f x) (fun _ _ _ _ => rfl) ⟨G,u,t⟩

end Ternary.TwinstarAssign
