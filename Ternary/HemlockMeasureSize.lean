import Ternary.HemlockMeasurePatch

/-! Exact dimension remaining after independent readings. -/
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
theorem exactCount (u : Linear U) (p : Free (onSet U X) A) :
    deg U (off X (scope A)) + A.length = deg U X := by
  obtain ⟨B,r,t,b⟩ := TwinstarCode.exactSize U (off X (scope A))
  rw [←b,←List.length_append]
  refine Nat.le_antisymm (TwinstarField.upper u (patch p r)) (TwinstarField.lower u ?_)
  intro F h e
  apply t F
  · exact (masked _ _).mpr ⟨h,fun _ a => e _ (List.mem_append.mpr (Or.inr a))⟩
  exact fun _ a => e _ (List.mem_append.mpr (Or.inl a))

theorem inside (p : Free (onSet U X) A) : Within X A := by
  induction A with
  | nil => intro _ h; cases h
  | cons x A ih =>
    obtain ⟨⟨F,f,t,_⟩,s⟩ := p
    intro y a
    rcases List.mem_cons.mp a with e|e
    · subst y; exact f.2 x t
    exact ih s y e

end Ternary.HemlockMeasure
