import Ternary.TwinstarSplitTotal

/-! Projecting and then shortening gives an exact difference of dimensions. -/
namespace Ternary.TwinstarPairing
open Cycle Lift
set_option maxHeartbeats 12130000
set_option maxRecDepth 12136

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
theorem dimension (v : Linear V) (Y Z : Set n) :
    deg V Y+deg (project V Y) Z=deg V (cup Y Z) := by
  obtain ⟨A,p,t,a⟩ := TwinstarCode.exactSize (project V Y) Z
  obtain ⟨B,q,u,b⟩ := TwinstarCode.exactSize V Y
  have l := TwinstarField.upper v (TwinstarSplit.independent p q)
  have r := TwinstarField.lower v (TwinstarSplit.total t u)
  rw [←b,←a,←List.length_append]
  exact Nat.le_antisymm l r

theorem usual (Y Z : Set n) : dim Y+deg (project Even Y) Z=dim (cup Y Z) := by
  have a := dimension (V:=Even) (TraceCode.linear n) Y Z
  rwa [TwinstarCode.usual,TwinstarCode.usual] at a

end Ternary.TwinstarPairing
