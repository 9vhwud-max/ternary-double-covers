import Ternary.NerineChildRemain

/-! Slice at the requested Boolean answer. -/
namespace Ternary.NerineSplit
open Cycle Lift
set_option maxHeartbeats 20910000
set_option maxRecDepth 20916

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent
open NerineRegion
open NerineBudget
open NerineSift
open NerineBalance
open NerineChild
def selectBit (p : α → Bool) (b : Bool) : α → Bool :=
  fun z => p z == b

theorem choose (p : α → Bool) (b : Bool) (z : α) :
    selectBit p b z = true ↔ p z = b := beq_iff_eq

theorem select_true (p : α → Bool) : selectBit p true = p := by
  funext a
  unfold selectBit
  cases p a <;> rfl

end Ternary.NerineSplit
