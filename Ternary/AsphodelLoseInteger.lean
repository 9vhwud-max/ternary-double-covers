import Ternary.AsphodelLimitPowers

/-! Use a ceiling with one unit of slack. -/
namespace Ternary.AsphodelLose
open Cycle Lift
set_option maxHeartbeats 15960000
set_option maxRecDepth 15966

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelLow AsphodelFans AsphodelShelf
variable {d t M H r R q s U Y : Nat} {L : List (Box d)}
open AsphodelLimit
/-- Deliberately round up even at an exact multiple. -/
def raise (a b : Nat) := a / b + 1

theorem bracket (a b : Nat) (hb : 0<b) (h : b≤a) :
    a≤b*raise a b ∧ b*raise a b≤2*a := by
  have e := Nat.div_add_mod a b
  have p := Nat.mod_lt a hb
  rw [raise,Nat.mul_add,Nat.mul_one]
  omega

end Ternary.AsphodelLose
