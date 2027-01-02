import Ternary.OleariaOutCount

/-! Adding an unused test increases the outgoing charge only if it is held. -/
namespace Ternary.OleariaOut
open Cycle Lift
set_option maxHeartbeats 21410000
set_option maxRecDepth 21416

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter OleariaHold OleariaPins OleariaMinimal OleariaTrigger
open OleariaLimit OleariaSkip OleariaExtend OleariaRemaining
variable {f g : List (α → Bool) → Nat}
open OleariaFace
open OleariaCube
theorem send_more (u a : Nat) (X : List α) (R S : List (α → Bool)) (p : α → Bool) :
    send u a X (p::R) S=site u a X S*held X S p + send u a X R S := by
  unfold send
  rw [first_unused,Nat.mul_add]

end Ternary.OleariaOut
