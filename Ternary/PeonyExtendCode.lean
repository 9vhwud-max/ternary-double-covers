import Ternary.PeonyExtendList

/-! Split signed parity along the two parts of the basis. -/
namespace Ternary.PeonyExtend
open Cycle Lift
set_option maxHeartbeats 22160000
set_option maxRecDepth 22166

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyOrder
open PeonyTransport
open PeonyRead
open PeonySafe
open PeonyGate
open PeonyRoot
open PeonyOrigin
open PeonyChoose
open PeonyRest
open PeonyFeed
theorem code_append (P Q : List (α → Bool)) (x : α) :
    code (P++Q) x = (code P x == code Q x) := by
  induction P with
  | nil =>
    change code Q x=(true == code Q x)
    cases code Q x <;> rfl
  | cons p P ih =>
    rw [List.cons_append,more,more,ih]
    exact (show ∀ i j k : Bool, (i == (j == k))=((i == j) == k)
      from by decide) _ _ _

end Ternary.PeonyExtend
