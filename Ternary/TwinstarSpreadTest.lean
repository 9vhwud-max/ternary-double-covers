import Ternary.TwinstarSpreadPass

/-! Characterization of point-minimal obstructions. -/
namespace Ternary.TwinstarSpread
open Cycle Lift
set_option maxHeartbeats 12000000
set_option maxRecDepth 12006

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
theorem characterize :
    Critical X L ↔ (∃ x, X x=true) ∧ ∀ x, X x=true → Rooted X L x := by
  constructor
  · exact fun h => ⟨TwinstarEdge.live h,fun _ u => TwinstarGraph.rooted h u⟩
  rintro ⟨⟨x,h⟩,r⟩
  constructor
  · rw [number (r x h)]
    omega
  rintro Y ⟨v,y,t,b⟩
  rw [←TwinstarGraph.paid v]
  exact pass (r y t) v b _ (IbisTilt.refl _)

theorem detect :
    (¬∃ A, Selection X L A) ↔
    ∃ Y, Incl Y X ∧ (∃ x, Y x=true) ∧ ∀ x, Y x=true → Rooted Y L x := by
  rw [←IbisPoint.basis]
  constructor
  · intro e
    obtain ⟨Y,t,p⟩ := TwinstarMissing.existsCritical e
    exact ⟨Y,t,characterize.mp p⟩
  rintro ⟨Y,t,p⟩ a
  exact Nat.not_lt.mpr (a Y t) (characterize.mpr p).1

end Ternary.TwinstarSpread
