import Ternary.OleariaCubePay

/-! Record the positions at one specified bill. -/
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
def site (u a : Nat) (X : List α) (S : List (α → Bool)) :=
  if a*bill X S=u then 1 else 0

def send (u a : Nat) (X : List α) (R S : List (α → Bool)) :=
  site u a X S * waiting X S R

theorem send_nil (u a : Nat) (X : List α) (S : List (α → Bool)) :
    send u a X [] S=0 := Nat.mul_zero _

end Ternary.OleariaOut
