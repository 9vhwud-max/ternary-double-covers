import Ternary.TwinstarBlockerRank

/-! One actual obstruction carrying all root, erasure and dark-window constraints. -/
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
def Obstruction (L : List (Box n)) (X : Set n) :=
  dim X=price L X+1 ∧
  Incl X (IbisGoal.twice (keep L X)) ∧
  (∀ x, X x=true → Rooted X L x) ∧
  mass X+2^n+loss L X≤2*debt L X ∧
  (∀ W, Safe L (off X W) → dim X+lost L X W<2*localRank X W) ∧
  ∀ φ, LinearCheck φ → Active φ X →
    ∃ F, Hole L X F ∧ φ F=true ∧ ∀ W, lost L X (cup W F)≤localRank X W

theorem forced (g : Double L) (h : Critical X L) : Obstruction L X := by
  have p := TernShift.even g
  refine ⟨TwinstarEdge.size h,?_,fun _ a => TwinstarGraph.rooted h a,
    TwinstarMajority.pressure p h,fun _ s => TwinstarBlocker.necessary p h s,
    fun _ e v => TwinstarCriterion.escape h e v⟩
  intro x t
  exact decide_eq_true ((IbisSum.tallyEq L t).trans (g _))

theorem locate (g : Double L) (u : L.length<2^n) : ∃ X, Obstruction L X := by
  have v : price L (full n)<dim (full n) := by
    rw [IbisPoint.unconditioned]
    exact Nat.lt_of_le_of_lt (IbisMasks.limited _ _) u
  obtain ⟨X,_,h⟩ := TwinstarMissing.shrink L (full n) v
  exact ⟨X,forced g h⟩

end Ternary.TwinstarLower
