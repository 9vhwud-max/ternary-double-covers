import Ternary.OleariaDeleteFirst

/-! Preserve minimality on the positive branch. -/
namespace Ternary.OleariaFull
open Cycle Lift
set_option maxHeartbeats 21310000
set_option maxRecDepth 21316

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter
open OleariaHold
open OleariaPins
open OleariaRetain
open OleariaIncrease
open OleariaMinimal
open OleariaDelete
theorem pass (h : Peak u a X (p::P)) :
    Peak u (2*a) (X.filter p) P := by
  constructor
  · rw [←scale,h.1]
  intro S e v
  rw [←scale]
  exact h.2 _ (e.cons_cons p) (by simp [v])

end Ternary.OleariaFull
