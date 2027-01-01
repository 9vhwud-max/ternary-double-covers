import Ternary.TwinstarDualLeast

/-! Select by induction, reducing the supported space at each step. -/
namespace Ternary.TwinstarLattice
open Cycle Lift
set_option maxHeartbeats 12060000
set_option maxRecDepth 12066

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
theorem advance (t : Total (onSet V (off X (site x))) A) :
    Total (onSet V X) (x::A) := by
  rintro F ⟨h,u⟩ a
  refine t F ⟨h,TwinstarMissing.avoid u ?_⟩ (fun y b => a y (List.mem_cons_of_mem _ b))
  intro y b
  cases c : site x y with
  | false => rfl
  | true =>
    have e := a y (List.mem_cons.mpr (Or.inl (IbisCases.atSite.mp c)))
    rw [e] at b; contradiction

theorem supply (v : Linear V) (h : Fits V X L) :
    ∃ A, Picks L A ∧ Total (onSet V X) A := by
  induction L generalizing X with
  | nil =>
    have u : deg V X≤0 := h X (IbisTilt.refl _)
    exact ⟨[],Picks.empty,TwinstarField.zero (Nat.eq_zero_of_le_zero u)⟩
  | cons g L ih =>
    by_cases p : Fits V X L
    · obtain ⟨A,q,t⟩ := ih p
      exact ⟨A,Picks.pass q,t⟩
    obtain ⟨x,u,k⟩ := TwinstarDual.serve v h p
    obtain ⟨A,q,t⟩ := ih k
    exact ⟨x::A,Picks.choose u q,advance t⟩

end Ternary.TwinstarLattice
