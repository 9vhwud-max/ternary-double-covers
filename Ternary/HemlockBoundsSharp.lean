import Ternary.HemlockPruneCommon

/-! The common-reading criterion in both directions. -/
namespace Ternary.HemlockBounds
open Cycle Lift
set_option maxHeartbeats 12880000
set_option maxRecDepth 12886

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
def Common (U V : Set n → Prop) (X : Set n) (A : List (Pt n)) :=
  Free (onSet U X) A ∧ Free V A

theorem sharp (u : Linear U) (v : Linear V) :
    Bound U V X d ↔ ∃ A, Common U V X A ∧ deg U X ≤ A.length+d := by
  constructor
  · intro b
    obtain ⟨A,p,t,r⟩ := HemlockPrune.joint u v b
    exact ⟨A,⟨p,t⟩,r⟩
  rintro ⟨A,⟨s,t⟩,a⟩
  apply HemlockMatch.upper u v t
  have h := HemlockMeasure.exactCount u s
  omega

theorem weak (u : Linear U) (v : Linear V)
    (s : Common U V X A) (i : Incl Y X) :
    deg U Y + A.length ≤ rate V Y + deg U X := by
  have e := HemlockMeasure.exactCount u s.1
  have h := HemlockMatch.upper u v s.2
    (Nat.le_refl (deg U (off X (scope A)))) Y i
  omega

theorem least {P : Nat → Prop} {j : Nat} (a : P j) :
    ∃ k, P k ∧ ∀ i, P i → k ≤ i := by
  by_cases q : ∀ i, P i → j ≤ i
  · exact ⟨j,a,q⟩
  have w : ∃ i, i < j ∧ P i := by
    apply Classical.byContradiction
    intro t
    exact q fun i h => Nat.le_of_not_lt fun u => t ⟨i,u,h⟩
  obtain ⟨i,h,p⟩ := w
  exact least (j:=i) p
termination_by j

end Ternary.HemlockBounds
