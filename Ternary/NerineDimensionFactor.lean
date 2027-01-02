import Ternary.NerineDimensionTwo

/-! An occupied positive half has relative size one or one half. -/
namespace Ternary.NerineDimension
open Cycle Lift
set_option maxHeartbeats 21100000
set_option maxRecDepth 21106

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent
open NerineRegion
open NerineBudget
open NerineSift
open NerineBalance
open NerineChild
open NerineSplit
open NerinePaths
open NerineUniform
open NerineSupport
open NerineFault
open NerineFirst
open NerineExtreme
open NerineParity
open NerineBias
open NerineRelation
open NerineCouple
open NerineForced
open NerineExtract
open NerineBasis
open NerineCells
open NerineRealize
open NerineStable
open NerineFibre
open NerineCommon
theorem factor (h : EvenCells X (p::P)) (a : x∈X) (c : p x=true) :
    X.length=(X.filter p).length ∨ X.length=2*(X.filter p).length := by
  by_cases u : ∀ z∈X, p z=true
  · exact Or.inl (congrArg List.length (List.filter_eq_self.mpr u).symm)
  have v : ∃ z∈X, p z=false := by
    apply Classical.byContradiction
    intro g
    apply u
    intro z b
    cases e : p z
    · exact False.elim (g ⟨z,b,e⟩)
    rfl
  obtain ⟨z,b,e⟩ := v
  exact Or.inr (two h a b c e)

end Ternary.NerineDimension
