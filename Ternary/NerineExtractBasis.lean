import Ternary.NerineForcedExtend

/-! Choose coordinates that are fair and detect all ternary sums. -/
namespace Ternary.NerineExtract
open Cycle Lift
set_option maxHeartbeats 21030000
set_option maxRecDepth 21036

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
def Frame (X : List α) (P R : List (α → Bool)) :=
  R.Sublist P ∧ Fair X R ∧
  ∀ x∈X, ∀ y∈X, ∀ z∈X, ∀ w∈X, Quad R x y z w → Quad P x y z w

theorem blank (X : List α) : Frame X [] [] :=
  ⟨.refl _,empty X,fun _ _ _ _ _ _ _ _ h => h⟩

end Ternary.NerineExtract
