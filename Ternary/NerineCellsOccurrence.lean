import Ternary.NerineBasisExist

/-! Read the full answer cell of an actual row. -/
namespace Ternary.NerineCells
open Cycle Lift
set_option maxHeartbeats 21050000
set_option maxRecDepth 21056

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
def cell (X : List α) (P : List (α → Bool)) (x : α) :=
  fibre X P (fun p => p x)

theorem row : y∈cell X P x ↔ y∈X ∧ ∀ p∈P, p y=p x := belongs _

theorem head (X : List α) (p : α → Bool) (P : List (α → Bool)) (x : α) :
    cell X (p::P) x=cell (X.filter (selectBit p (p x))) P x := rfl

end Ternary.NerineCells
