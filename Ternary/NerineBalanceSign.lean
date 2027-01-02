import Ternary.NerineBalanceLevel

/-! Balance persists when the first event is complemented. -/
namespace Ternary.NerineBalance
open Cycle Lift
set_option maxHeartbeats 20890000
set_option maxRecDepth 20896

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent
open NerineRegion
open NerineBudget
open NerineSift
theorem flip (h : Fair X (p::P)) :
    Fair X ((fun x => !p x)::P) := by
  intro S hs
  rcases List.sublist_cons_iff.mp hs with e | ⟨Q,rfl,g⟩
  · exact h _ (e.cons _)
  have t := halves X p Q
  rw [h _ (g.cons_cons p),h _ (g.cons p)] at t
  omega

end Ternary.NerineBalance
