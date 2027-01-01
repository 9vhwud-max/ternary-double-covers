import Ternary.TwinstarPairingCut

/-! The projected solution can be independent and avoid the whole hidden region. -/
namespace Ternary.TwinstarMerge
open Cycle Lift
set_option maxHeartbeats 12140000
set_option maxRecDepth 12146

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
theorem choose (v : Linear V) (t : Price V Y X L) :
    ∃ A, Picks L A ∧ Free (onSet (project V Y) X) A ∧
      Total (onSet (project V Y) X) A ∧ Within (off X Y) A ∧
      A.length+deg V Y=deg V (cup Y X) := by
  obtain ⟨B,p,u⟩ := (TwinstarPairing.paid (V:=V) v).mp t
  obtain ⟨A,a,f,q⟩ := IbisSharp.prune p (onSet (project V Y) X)
  have d : Total (onSet (project V Y) X) A := fun F e z => u F e (q F e z)
  refine ⟨A,a,f,d,TwinstarImage.within f,?_⟩
  have w : Linear (project V Y) := TwinstarImage.linear (V:=V) v Y
  have j := TwinstarField.upper w f
  have k := TwinstarField.lower w d
  rw [Nat.le_antisymm j k,Nat.add_comm]
  exact TwinstarPairing.dimension (V:=V) v Y X

end Ternary.TwinstarMerge
