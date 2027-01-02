import Ternary.NerineSupportProper

/-! The whole trailing list balances before dividing rows. -/
namespace Ternary.NerineSupport
open Cycle Lift
set_option maxHeartbeats 20940000
set_option maxRecDepth 20946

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
theorem trailing (h : Strict X (p::P)) : Fair X P := by
  intro S e
  apply h _ (e.cons p)
  rw [List.length_cons]
  exact Nat.lt_succ_of_le e.length_le

end Ternary.NerineSupport
