import Ternary.TwinstarLowerLocate

/-! This simultaneous obstruction exactly certifies failure of a full representative basis. -/
namespace Ternary.TwinstarLower
open Cycle Lift
set_option maxHeartbeats 12230000
set_option maxRecDepth 12236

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
theorem equivalent (g : Double L) :
    (¬∃ A, Selection (full n) L A) ↔ ∃ X, Obstruction L X := by
  rw [←IbisPoint.basis]
  constructor
  · intro e
    obtain ⟨X,_,h⟩ := TwinstarMissing.existsCritical e
    exact ⟨X,forced g h⟩
  rintro ⟨X,u⟩ t
  have a := t X (fun _ _ => rfl)
  have b := u.1
  omega

theorem lower (g : Double L) (h : ∀ X, ¬Obstruction L X) : 2^n≤L.length := by
  apply Nat.le_of_not_lt
  intro a
  obtain ⟨X,b⟩ := locate g a
  exact h X b

end Ternary.TwinstarLower
