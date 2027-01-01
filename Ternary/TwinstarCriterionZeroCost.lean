import Ternary.TwinstarCriterionAbsorb

/-! Admissible holes can be erased for free in every contact-loss test. -/
namespace Ternary.TwinstarCriterion
open Cycle Lift
set_option maxHeartbeats 12180000
set_option maxRecDepth 12186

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
theorem free (h : Critical X L) :
    Pays L X F ↔ ∀ W, lost L X (cup W F)≤localRank X W := by
  constructor
  · exact fun t W => (test h W F).mpr (t _ (TwinstarMissing.left _ _))
  intro p Y t
  have z := (test h (comp Y) F).mp (p _)
  rwa [restored t] at z

theorem escape (h : Critical X L) (e : LinearCheck φ) (v : Active φ X) :
    ∃ F, Hole L X F ∧ φ F=true ∧ ∀ W, lost L X (cup W F)≤localRank X W := by
  obtain ⟨F,u,a⟩ := TwinstarKernel.realize h e v
  exact ⟨F,u,a,(free h).mp (TwinstarZone.necessary u)⟩

end Ternary.TwinstarCriterion
