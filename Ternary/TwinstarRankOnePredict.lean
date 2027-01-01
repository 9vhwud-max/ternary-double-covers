import Ternary.TwinstarCriterionZeroCost

/-! Bound local rank by any determining list of readings. -/
namespace Ternary.TwinstarRankOne
open Cycle Lift
set_option maxHeartbeats 12190000
set_option maxRecDepth 12196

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
def Predicted (X W : Set n) (A : List (Pt n)) :=
  ∀ G, Supported X G → Null A G → IbisRegion.Zero W G

theorem charge (t : Predicted X W A) : localRank X W≤A.length := by
  obtain ⟨B,_,p,b⟩ := IbisFour.basis (off X W)
  have k : Total (Supported X) (B++A) := by
    intro G h z
    have q := t G h (fun x e => z x (List.mem_append.mpr (Or.inr e)))
    have j : Supported (off X W) G := by
      refine ⟨h.1,?_⟩
      rw [TwinstarRobust.outside]
      intro x a
      exact (IbisOrder.test.mp a).elim (h.2 x) (q x)
    exact p G j (fun x e => z x (List.mem_append.mpr (Or.inl e)))
  obtain ⟨C,r,_,c⟩ := IbisFour.basis X
  have a := TraceField.compare (IbisSharp.linear X) r k
  rw [List.length_append,b,c] at a
  unfold localRank
  omega

end Ternary.TwinstarRankOne
