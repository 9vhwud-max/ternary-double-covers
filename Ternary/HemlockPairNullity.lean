import Ternary.HemlockPairKernel

/-! Triangular masks with controlled nullity. -/
namespace Ternary.HemlockPair
open Cycle Lift
set_option maxHeartbeats 12900000
set_option maxRecDepth 12906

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
open HemlockBounds (Common)
open HemlockRead (dot)
theorem equal (u : Linear U) (p : Free V A) (X : Set n) :
    deg (silent U V A) X = deg U (off X (scope A)) := by
  obtain ⟨B,h,s,a⟩ := TwinstarCode.exactSize (silent U V A) X
  rw [test p] at h s
  rw [←a]
  exact Nat.le_antisymm (TwinstarField.upper u h) (TwinstarField.lower u s)

theorem certified (u : Linear U) (v : Linear V) (b : Bound U V X d) :
    ∃ A, Within X A ∧ Free V A ∧ deg (silent U V A) X ≤ d := by
  obtain ⟨A,t,p,h⟩ := HemlockStep.extract u v b
  exact ⟨A,t,p,by rwa [equal u p]⟩

end Ternary.HemlockPair
