import Ternary.OleariaHoldMono

/-! A held coordinate doubles the positive bill when added. -/
namespace Ternary.OleariaPins
open Cycle Lift
set_option maxHeartbeats 21260000
set_option maxRecDepth 21266

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter
open OleariaHold
theorem forced (h : held X P p=1) : bill X (p::P)=2*bill X P := by
  have t := List.filter_eq_self.mpr (holds.mp h)
  rw [next]
  unfold bill
  rw [commute,t]

end Ternary.OleariaPins
