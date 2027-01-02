import Ternary.NerineStableFourth

/-! Recover the affine support directly from integrality. -/
namespace Ternary.NerineStable
open Cycle Lift
set_option maxHeartbeats 21070000
set_option maxRecDepth 21076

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
def Closed (X : List α) (P : List (α → Bool)) :=
  ∀ x∈X, ∀ y∈X, ∀ z∈X, ∃ w∈X, Quad P x y z w

theorem closed (i : Integral X P) : Closed X P := by
  obtain ⟨R,h⟩ := frame i
  exact fun _ a _ b _ c => fourth h a b c

end Ternary.NerineStable
