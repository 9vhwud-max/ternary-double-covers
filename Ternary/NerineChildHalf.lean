import Ternary.NerineBalanceSign

/-! The first positive branch has half the labels. -/
namespace Ternary.NerineChild
open Cycle Lift
set_option maxHeartbeats 20900000
set_option maxRecDepth 20906

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent
open NerineRegion
open NerineBudget
open NerineSift
open NerineBalance
theorem half (h : Fair X (p::P)) : 2*(X.filter p).length=X.length := by
  have v := h [p] (List.Sublist.cons_cons p (List.nil_sublist _))
  rwa [next,zero] at v

end Ternary.NerineChild
