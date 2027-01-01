import Ternary.HemlockMatchEquivalence

/-! Patching a basis outside a prescribed observation set. -/
namespace Ternary.HemlockMeasure
open Cycle Lift
set_option maxHeartbeats 12860000
set_option maxRecDepth 12866

open TraceLine (Pt Even)
open TraceList (Null Free Linear Total reduceAt)
open IbisRegion (Set rank Within points)
open IbisSlice (comp)
open IbisOrder (cup)
open IbisFour (dim Supported)
open IbisPrice (full)
open IbisTilt (Incl cap)
open IbisCases (site scope)
open TwinstarMissing (less off)
open TwinstarCode (deg onSet)
variable {n d i j : Nat} {x y : Pt n} {A B C : List (Pt n)}
variable {U V J : Set n → Prop} {X Y Z W F G : Set n}
open HemlockRate (rate)
open HemlockPoint (Reads)
open HemlockTight (Bound Tight Positive)
open HemlockCross (Good)
theorem masked (F : Set n) (A : List (Pt n)) :
    onSet U (off X (scope A)) F ↔ onSet U X F ∧ Null A F := by
  constructor
  · intro h
    refine ⟨TwinstarCode.mono (TwinstarMissing.left _ _) h,?_⟩
    intro x t
    cases r : F x with
    | false => rfl
    | true =>
      have q := (TwinstarMissing.mem.mp (h.2 _ r)).2
      rw [IbisCases.mem.mpr t] at q; contradiction
  rintro ⟨h,p⟩
  refine ⟨h.1,TwinstarMissing.avoid h.2 ?_⟩
  intro z q
  cases t : scope A z with
  | false => rfl
  | true =>
    have v := p z (IbisCases.mem.mp t)
    rw [v] at q; contradiction

theorem patch (p : Free (onSet U X) A)
    (s : Free (onSet U (off X (scope A))) B) : Free (onSet U X) (B++A) := by
  induction B with
  | nil => exact p
  | cons x B ih =>
    obtain ⟨⟨F,h,t,q⟩,b⟩ := s
    obtain ⟨v,r⟩ := (masked _ _).mp h
    refine ⟨⟨F,v,t,?_⟩,ih b⟩
    intro y a
    exact (List.mem_append.mp a).elim (q y) (r y)

end Ternary.HemlockMeasure
