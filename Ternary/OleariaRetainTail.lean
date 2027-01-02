import Ternary.OleariaRetainSample

/-! Appending a selected constraint preserves earlier pins. -/
namespace Ternary.OleariaRetain
open Cycle Lift
set_option maxHeartbeats 21270000
set_option maxRecDepth 21276

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter
open OleariaHold
open OleariaPins
theorem extra (X : List α) (p : α → Bool) (P : List (α → Bool)) :
    pins X P ≤ pins X (p::P) := by
  rw [pins]
  exact Nat.le_add_left_of_le (thin List.filter_sublist.subset P)

end Ternary.OleariaRetain
