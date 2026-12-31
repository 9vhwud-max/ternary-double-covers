import Ternary.ReefTestBudget

/-! Room for the previous height without any divisibility restriction. -/
namespace Ternary.ReefTest
open Cycle Lift
set_option maxHeartbeats 9940000
set_option maxRecDepth 9946

open GroveBulk (Portal)
open Wrenlet (Built)
open ReefNumber (Yield)
open ReefPieces (price)
variable {k F A N h i j t d b r G L n m e c U T W C p q : Nat}
open ReefWindow (Window)
open ReefNotice (Target)
theorem room (l : 2≤W) (p : 2*m≤C) :
    C*W^h+m*W^(h+1)≤C*W^(h+1) := by
  have a := Nat.mul_le_mul_right (C*W^h) l
  have b := Nat.mul_le_mul_right (W^(h+1)) p
  rw [Nat.pow_succ,Nat.mul_assoc 2] at b
  rw [Nat.pow_succ,Nat.mul_comm _ W, Nat.mul_left_comm C W]
  have s : 2*(m*(W*W^h))≤W*(C*W^h) := by
    rw [Nat.mul_comm W (W^h),Nat.mul_left_comm W C,Nat.mul_comm W (W^h)]
    exact b
  omega

theorem amount (B : Portal k F A) (u : 0<k)
    (l : d≤B.board.d*k^(h+1)) :
    capital B*(base k F)^h+4*A*price B (h+1)*d≤capital B*(base k F)^(h+1) := by
  exact Nat.le_trans (Nat.add_le_add (Nat.le_refl _) (batch B l))
    (room (size u (GroveBulk.positive B)) (Nat.le_succ _))

end Ternary.ReefTest
