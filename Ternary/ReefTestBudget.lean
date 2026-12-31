import Ternary.ReefNoticeImprove

/-! Bounding the dimension of a complete repetition batch. -/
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
def base (k F : Nat) := 2*k*F

def fee (B : Portal k F A) := 4*A*B.board.keys.length*B.board.d

def capital (B : Portal k F A) := 2*fee B+1

theorem positive (B : Portal k F A) : 0<capital B := Nat.succ_pos _

theorem size (u : 0<k) (v : 0<F) : 2≤base k F := by
  have j := Nat.mul_le_mul_left 2 (show 1≤k*F from Nat.mul_pos u v)
  rw [Nat.mul_one,←Nat.mul_assoc] at j; exact j

theorem batch (B : Portal k F A) (l : d≤B.board.d*k^h) :
    4*A*price B h*d≤fee B*(base k F)^h := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ l)
  have e : base k F=(2*F)*k := by unfold base; ac_rfl
  rw [e,Nat.mul_pow,price,fee]
  exact Nat.le_of_eq (by ac_rfl)

end Ternary.ReefTest
