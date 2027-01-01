import Ternary.TwinstarFacePoint

/-! A nonempty line-even support has unit supported dimension. -/
namespace Ternary.TwinstarFace
open Cycle Lift
set_option maxHeartbeats 12150000
set_option maxRecDepth 12156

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
theorem single (u : Even F) (q : F x=true) : dim F=1 := by
  obtain ⟨A,p,t,a⟩ := TwinstarCode.exactSize Even F
  have k := TraceField.same (TwinstarCode.linear (TraceCode.linear n) F) p t
    (reference u q) (unique u q)
  rw [a,TwinstarCode.usual] at k
  exact k

theorem inside (p : Supported X F) : Incl F X := by
  rw [←TwinstarCode.ordinary] at p
  exact p.2

end Ternary.TwinstarFace
