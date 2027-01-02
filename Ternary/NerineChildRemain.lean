import Ternary.NerineChildHalf

/-! All positive marginal constraints survive in this half. -/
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
theorem remain (h : Fair X (p::P)) : Fair (X.filter p) P := by
  intro S e
  have v := h _ (e.cons_cons p)
  rw [next,←half h] at v
  omega

end Ternary.NerineChild
