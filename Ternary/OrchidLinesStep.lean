import Ternary.OrchidLinesBills

/-! A test acts on both side predicates at once. -/
namespace Ternary.OrchidLines
open Cycle Lift
set_option maxHeartbeats 21730000
set_option maxRecDepth 21736

open Lower Chart
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineRail NerineTwo NerineWide OleariaFace OleariaShare OleariaScope
variable {α : Type} {X Y Z U V W : List α} {x y z : α}
variable {p q s t : α → Bool} {P : List (α → Bool)}
variable {C : List (Col α)} {c A B : Col α} {d k n : Nat}
variable {i j a b e f : Fin 3}
open OrchidSilence
open OrchidUnit
open OrchidWitness
open OrchidTest
open OrchidCost
theorem step_test (x : α) (Y : List α) (p t : α → Bool) :
    (((x::Y).filter p).filter t).length =
    (p x && t x).toNat+((Y.filter p).filter t).length := by
  cases a : p x <;> cases b : t x <;> simp [a,b,Nat.add_comm]

theorem local_price (a b c t : Bool) (h : a=true → b=true → c=false) :
    (a && t).toNat+(b && t).toNat≤(c && t).toNat+
      ((a && !c).toNat+(b && !c).toNat) := by
  revert a b c t
  decide

end Ternary.OrchidLines
