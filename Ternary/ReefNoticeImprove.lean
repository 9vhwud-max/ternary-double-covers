import Ternary.ReefNoticeRepeat

/-! From the height h error target to the height h plus one target. -/
namespace Ternary.ReefNotice
open Cycle Lift
set_option maxHeartbeats 9930000
set_option maxRecDepth 9936

open GroveBulk (Portal)
open Wrenlet (Built)
open ReefNumber (Yield)
open ReefPieces (price)
variable {k F A N h i j t d b r G L n m e c U T W C p q : Nat}
open ReefWindow (Window)
theorem improve (u : Yield (A^(h+1)) L d) (p : 0<L) (v : Target (A^h) n) :
    Target (A^(h+1)) (n+4*A*L*d) := by
  obtain ⟨e,w,t⟩ := v
  apply repeatRows u p w
  rw [Nat.pow_succ]
  calc
    _ = A*(A^h*e) := by ac_rfl
    _ ≤ A*(4*2^n) := Nat.mul_le_mul_left _ t
    _ = _ := by ac_rfl

theorem first (n : Nat) : Target 1 n :=
  ⟨2^n,Meadowpipit.doubled n,Nat.mul_le_mul_right (2^n) (by decide : 1≤4)⟩

end Ternary.ReefNotice
