import Ternary.TwinstarFieldBounds

/-! Comparing subcodes and detecting the zero space. -/
namespace Ternary.TwinstarField
open Cycle Lift
set_option maxHeartbeats 12020000
set_option maxRecDepth 12026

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
theorem weak (e : ∀ F, V F → Even F) (X : Set n) : deg V X≤dim X := by
  obtain ⟨A,p,_,a⟩ := TwinstarCode.exactSize V X
  rw [←a]
  apply IbisFour.upper
  rw [←TwinstarCode.ordinary]
  exact enlarge (fun F h => ⟨e F h.1,h.2⟩) p

theorem zero (h : deg V X=0) : Total (onSet V X) [] := by
  obtain ⟨A,_,p,a⟩ := TwinstarCode.exactSize V X
  rwa [List.length_eq_zero_iff.mp (a.trans h)] at p

theorem vanish (h : onSet V X F) (e : X x=false) : F x=false := by
  cases b : F x with
  | false => rfl
  | true => have t := h.2 x b; rw [e] at t; contradiction

end Ternary.TwinstarField
