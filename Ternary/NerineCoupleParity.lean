import Ternary.NerineCoupleTest

/-! A ternary equality also holds for any parity of the tests. -/
namespace Ternary.NerineCouple
open Cycle Lift
set_option maxHeartbeats 21010000
set_option maxRecDepth 21016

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
theorem parity (h : Quad P x y z w) :
    code P w=(code P x ^^ code P y ^^ code P z) := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    have a := h p List.mem_cons_self
    have b := ih (weaken h (fun _ t => List.mem_cons_of_mem _ t))
    rw [more,more,more,more,a,b]
    exact (show ∀ i j k l m n : Bool, ((i ^^ j ^^ k) == (l ^^ m ^^ n)) =
      ((i == l) ^^ (j == m) ^^ (k == n)) from by decide) _ _ _ _ _ _

end Ternary.NerineCouple
