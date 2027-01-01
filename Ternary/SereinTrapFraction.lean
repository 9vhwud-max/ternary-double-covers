import Ternary.SereinTrapUniform

/-! Applying the integer price without division. -/
namespace Ternary.SereinTrap
open Cycle Lift
set_option maxHeartbeats 11460000
set_option maxRecDepth 11466

open Lower Chart Lapwing
open scoped Classical
variable {n k d : Nat}
open SereinWord (dot)
open SereinForm (V base plus form)
variable {α β : Type}
open SereinAngle (bit agree yes no)
variable {U : G k → V d} {v : V d}
open SereinEntry (Linear Free Iso Orth Frame)
variable {P : V d → G n}
open SereinTail (Probe Good)
open SereinClean (Family Valid rating)
open SereinTable (rows)
open SereinDrop (projected)
open SereinOrth (prod)
open SereinBalance (gain room)
theorem denominator (n : Nat) : 0<prod room n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos ih (SereinBalance.room_pos _)

theorem fraction {a b : Nat} (h : prod gain n*a≤prod room n*b) :
    3145668*a≤10000000*b := by
  apply Nat.le_of_mul_le_mul_left _ (denominator n)
  calc
    _ = 3145668*prod room n*a := by ac_rfl
    _ ≤ 10000000*prod gain n*a := Nat.mul_le_mul_right _ (uniform n)
    _ = 10000000*(prod gain n*a) := by ac_rfl
    _ ≤ 10000000*(prod room n*b) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

end Ternary.SereinTrap
