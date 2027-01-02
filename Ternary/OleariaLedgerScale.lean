import Ternary.OleariaLocalSum

/-! Multiply the delayed count bound by the common unit. -/
namespace Ternary.OleariaLedger
open Cycle Lift
set_option maxHeartbeats 21520000
set_option maxRecDepth 21526

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter OleariaHold OleariaPins OleariaMinimal OleariaTrigger
open OleariaLimit OleariaSkip OleariaExtend OleariaRemaining
variable {f g : List (α → Bool) → Nat}
open OleariaFace OleariaCube OleariaOut OleariaIn
open OleariaShare
open OleariaLayer
open OleariaTop
open OleariaZero
open OleariaLocal
theorem scale_reserve (z : r+(k+1)*t≤m) (u : Nat) :
    u*r+(k+1)*(u*t)≤m*u := by
  have e := Nat.mul_le_mul_left u z
  rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm u (k+1),Nat.mul_assoc,Nat.mul_comm u m] at e
  exact e

end Ternary.OleariaLedger
