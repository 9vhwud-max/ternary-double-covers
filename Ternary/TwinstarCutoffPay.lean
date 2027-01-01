import Ternary.TwinstarCutoffComplete

/-! A prescribed linear check brings the whole cut test into balance. -/
namespace Ternary.TwinstarCutoff
open Cycle Lift
set_option maxHeartbeats 12090000
set_option maxRecDepth 12096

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
theorem fits (h : Critical X L) (e : LinearCheck φ) (v : Active φ X) :
    Fits (kernel φ) X (keep L X) := by
  intro Y t
  rw [TwinstarGraph.paid t]
  by_cases r : ∃ x, X x=true ∧ Y x=false
  · exact Nat.le_trans (TwinstarField.weak (V:=kernel φ) (fun _ p => p.1) Y)
      (h.2 _ ⟨t,r⟩)
  have q : Y=X := by
    funext x
    cases a : Y x with
    | true => exact (t x a).symm
    | false =>
      cases b : X x with
      | false => rfl
      | true => exact False.elim (r ⟨x,b,a⟩)
  rw [q]
  have g := TwinstarTrim.strict e v
  have m := TwinstarEdge.size h
  omega

end Ternary.TwinstarCutoff
