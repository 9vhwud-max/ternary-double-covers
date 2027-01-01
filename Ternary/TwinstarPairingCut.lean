import Ternary.TwinstarPairingAdd

/-! Residual inequalities exactly pay every projected demand. -/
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
def Price (V : Set n → Prop) (Y X : Set n) (L : List (Box n)) :=
  ∀ Z, Incl Z X → deg V (cup Y Z)≤deg V Y+price L Z

theorem cut (v : Linear V) :
    Price V Y X L ↔ Fits (project V Y) X L := by
  unfold Price Fits
  simp only [←dimension (V:=V) v,Nat.add_le_add_iff_left]

theorem paid (v : Linear V) :
    Price V Y X L ↔ ∃ A, Picks L A ∧ Total (onSet (project V Y) X) A :=
  (cut v).trans (TwinstarLattice.criterion (TwinstarImage.linear v Y))

end Ternary.TwinstarPairing
