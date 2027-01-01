import Ternary.TwinstarEdgeContacts

/-! A puncture sets exactly one observation to zero. -/
namespace Ternary.TwinstarPath
open Cycle Lift
set_option maxHeartbeats 11980000
set_option maxRecDepth 11986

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
theorem reduce : Supported (off X (site x)) Z ↔ Supported X Z ∧ Z x=false := by
  unfold Supported
  rw [TwinstarRobust.outside]
  constructor
  · rintro ⟨p,a⟩
    exact ⟨⟨p,fun y h => a y (IbisOrder.test.mpr (Or.inl h))⟩,
      a x (IbisOrder.test.mpr (Or.inr (IbisCases.atSite.mpr rfl)))⟩
  rintro ⟨⟨p,a⟩,b⟩
  refine ⟨p,?_⟩
  intro y e
  rcases IbisOrder.test.mp e with h | h
  · exact a y h
  rw [IbisCases.atSite.mp h]
  exact b

theorem lift (p : Free (Supported (off X (site x))) A) :
    Free (Supported X) A := by
  induction A with
  | nil => exact True.intro
  | cons y A ih =>
    obtain ⟨⟨F,u,v,t⟩,w⟩ := p
    exact ⟨⟨F,(reduce.mp u).1,v,t⟩,ih w⟩

theorem finish (p : Total (Supported (off X (site x))) A) :
    Total (Supported X) (x::A) := by
  intro F t h
  exact p F (reduce.mpr ⟨t,h _ (by simp)⟩) (fun z a => h z (List.mem_cons_of_mem _ a))

end Ternary.TwinstarPath
