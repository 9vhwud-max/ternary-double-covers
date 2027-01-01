import Ternary.TwinstarMergeIndependent

/-! One representative test prescribes the whole residual space. -/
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
def Resolves (V : Set n → Prop) (Y X : Set n) (A : List (Pt n)) :=
  Within (off X Y) A ∧ ∀ F, onSet V (cup Y X) F → Null A F → onSet V Y F

theorem total (t : Resolves V Y X A) :
    Total (onSet (project V Y) X) A := by
  intro F b a
  obtain ⟨G,h,rfl⟩ := TwinstarImage.lift b
  have j : Null A G := by
    intro x p
    rw [←TwinstarImage.erase G Y (TwinstarMissing.mem.mp (t.1 x p)).2]
    exact a x p
  have q := (t.2 G h j).2
  intro x
  cases e : G x with
  | false => simp [off,IbisTilt.cap,e]
  | true => simp [off,IbisTilt.cap,comp,q x e]

theorem criterion (v : Linear V) :
    Price V Y X L ↔ ∃ A, Picks L A ∧ Resolves V Y X A := by
  constructor
  · intro t
    obtain ⟨A,a,_,u,b,_⟩ := choose v t
    exact ⟨A,a,b,fun _ => TwinstarSplit.recover u⟩
  rintro ⟨A,a,u⟩
  exact (TwinstarPairing.paid v).mpr ⟨A,a,total u⟩

end Ternary.TwinstarMerge
