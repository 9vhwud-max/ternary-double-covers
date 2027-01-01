import Ternary.AsphodelReceiptScale

/-! Clear the denominators in the scale definitions. -/
namespace Ternary.AsphodelReceipt
open Cycle Lift
set_option maxHeartbeats 15970000
set_option maxRecDepth 15976

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelLow AsphodelFans AsphodelShelf
variable {d t M H r R q s U Y : Nat} {L : List (Box d)}
open AsphodelLimit
open AsphodelLose
theorem ranges (g : Room d t M H) (r : Nat) :
    (16*r^2*t^3≤d^2*tol d t r ∧ d^2*tol d t r≤32*r^2*t^3) ∧
    (24*r^3*t^2≤d*slope d t r ∧ d*slope d t r≤48*r^3*t^2) := by
  obtain ⟨⟨a,b⟩,⟨c,e⟩⟩ := levels g
  have ua := Nat.mul_le_mul_left (16*r^2) a
  have ub := Nat.mul_le_mul_left (16*r^2) b
  have uc := Nat.mul_le_mul_left (24*r^3) c
  have ue := Nat.mul_le_mul_left (24*r^3) e
  unfold tol slope
  grind

end Ternary.AsphodelReceipt
