import Ternary.OleariaLedgerScale

/-! Merge upper counts with the reserve without rounding. -/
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
theorem merge (e : a+b≤m+t) (z : b+(k+1)*t≤m) :
    (k+1)*a+(k+2)*b≤(k+2)*m := by
  have v := Nat.mul_le_mul_left (k+1) e
  rw [Nat.mul_add,Nat.mul_add] at v
  rw [Nat.succ_mul (k+1) b,Nat.succ_mul (k+1) m]
  omega

end Ternary.OleariaLedger
