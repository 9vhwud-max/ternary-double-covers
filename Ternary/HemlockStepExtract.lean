import Ternary.HemlockStepContract

/-! A triangular list meeting every shortfall. -/
namespace Ternary.HemlockStep
open Cycle Lift
set_option maxHeartbeats 12840000
set_option maxRecDepth 12846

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
theorem extract {V : Set n → Prop} {X : Set n} (u : Linear U) (v : Linear V) (b : Bound U V X d) :
    ∃ A, Within X A ∧ Free V A ∧ deg U (off X (scope A)) ≤ d := by
  by_cases e : deg U X ≤ d
  · exact ⟨[],(fun _ h => by cases h),True.intro,
      Nat.le_trans (HemlockRate.enlarge (V:=U) u (TwinstarMissing.left _ _)) e⟩
  obtain ⟨x,t⟩ := HemlockCross.choose u v b (Nat.lt_of_not_le e)
  have r := keep v b t
  obtain ⟨A,h,f,k⟩ := extract (V:=reduceAt V x) u (TraceList.reduced (U:=V) v x) r
  refine ⟨A++[x],?_,HemlockLift.back f t.2.1,?_⟩
  · intro y a
    rcases List.mem_append.mp a with z|z
    · exact (TwinstarMissing.mem.mp (h y z)).1
    rw [List.mem_singleton.mp z]
    exact t.1
  rwa [HemlockLift.exchange]
termination_by (points X).length
decreasing_by exact TwinstarMissing.smaller (TwinstarMissing.remove t.1)

end Ternary.HemlockStep
