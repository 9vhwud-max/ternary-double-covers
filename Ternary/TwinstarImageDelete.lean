import Ternary.TwinstarKernelSeparate

/-! Project the code off a prescribed zero-cost region. -/
namespace Ternary.TwinstarImage
open Cycle Lift
set_option maxHeartbeats 12110000
set_option maxRecDepth 12116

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
def project (V : Set n → Prop) (Y : Set n) (G : Set n) :=
  ∃ F, V F ∧ off F Y=G

theorem erase (F Y : Set n) (a : Y x=false) : off F Y x=F x := by
  simp [off,IbisTilt.cap,comp,a]

theorem linear (v : Linear V) (Y : Set n) : Linear (project V Y) := by
  rintro _ _ ⟨F,p,rfl⟩ ⟨G,q,rfl⟩
  refine ⟨_,v p q,?_⟩
  funext x
  cases a : Y x <;> simp [off,IbisTilt.cap,comp,a]

theorem avoid (p : onSet (project V Y) Z F) (h : F x=true) : Y x=false := by
  obtain ⟨⟨G,_,rfl⟩,_⟩ := p
  exact (TwinstarMissing.mem.mp h).2

end Ternary.TwinstarImage
