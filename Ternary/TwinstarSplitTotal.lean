import Ternary.TwinstarSplitIndependent

/-! Unread projected coordinates vanish without observing hidden points. -/
namespace Ternary.TwinstarSplit
open Cycle Lift
set_option maxHeartbeats 12120000
set_option maxRecDepth 12126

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
theorem recover (t : Total (onSet (project V Y) Z) A) (q : onSet V (cup Y Z) F)
    (a : Null A F) : onSet V Y F := by
  have b := TwinstarImage.restrict q
  have z : Null A (off F Y) := fun x p => by simp [off,IbisTilt.cap,a x p]
  refine ⟨q.1,?_⟩
  intro x e
  have k := t _ b z x
  cases c : Y x with
  | true => rfl
  | false => rw [TwinstarImage.erase _ _ c,e] at k; contradiction

theorem total (t : Total (onSet (project V Y) Z) A) (s : Total (onSet V Y) B) :
    Total (onSet V (cup Y Z)) (B++A) := by
  intro F q z
  exact s _ (recover t q (fun x e => z x (List.mem_append.mpr (Or.inr e))))
    (fun x e => z x (List.mem_append.mpr (Or.inl e)))

end Ternary.TwinstarSplit
