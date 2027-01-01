import Ternary.HemlockPruneThin

/-! A single list free for both binary spaces. -/
namespace Ternary.HemlockPrune
open Cycle Lift
set_option maxHeartbeats 12870000
set_option maxRecDepth 12876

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
theorem keep (u : Linear U) (b : TraceLone.Spans (onSet U X) B A) :
    deg U (off X (scope B)) ≤ deg U (off X (scope A)) := by
  obtain ⟨C,p,_,e⟩ := TwinstarCode.exactSize U (off X (scope B))
  rw [←e]
  apply TwinstarField.upper u
  refine TwinstarField.enlarge ?_ p
  intro F r
  obtain ⟨f,h⟩ := (HemlockMeasure.masked _ _).mp r
  exact (HemlockMeasure.masked _ _).mpr ⟨f,b F f h⟩

theorem joint (u : Linear U) (v : Linear V) (b : Bound U V X d) :
    ∃ A, Free (onSet U X) A ∧ Free V A ∧ deg U X ≤ A.length+d := by
  obtain ⟨A,_,p,e⟩ := HemlockStep.extract u v b
  obtain ⟨B,s,a,t⟩ := cut (onSet U X) A
  have z := keep u t
  have q := HemlockMeasure.exactCount u s
  exact ⟨B,s,HemlockMatch.sublist p a,by omega⟩

end Ternary.HemlockPrune
