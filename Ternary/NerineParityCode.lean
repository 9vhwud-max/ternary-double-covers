import Ternary.NerineExtremeOpposite

/-! Record the parity of missed events. -/
namespace Ternary.NerineParity
open Cycle Lift
set_option maxHeartbeats 20980000
set_option maxRecDepth 20986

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
def code : List (α → Bool) → α → Bool
  | [],_ => true
  | p::P,z => p z == code P z

theorem more (p : α → Bool) (P : List (α → Bool)) (z : α) :
    code (p::P) z = (p z == code P z) := rfl

theorem one (p : α → Bool) (z : α) : code [p] z = p z := by
  rw [more]
  cases p z <;> rfl

end Ternary.NerineParity
