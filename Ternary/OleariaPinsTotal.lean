import Ternary.OleariaPinsForce

/-! Count the positions forced by all the other selected tests. -/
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
def pins (X : List α) : List (α → Bool) → Nat
  | [] => 0
  | p::P => held X P p + pins (X.filter p) P

theorem bound (X : List α) (P : List (α → Bool)) : pins X P≤P.length := by
  induction P generalizing X with
  | nil => exact Nat.le_refl _
  | cons p P ih =>
    rw [pins,List.length_cons]
    have e := bit X P p
    have r := ih (X.filter p)
    omega

end Ternary.OleariaPins
