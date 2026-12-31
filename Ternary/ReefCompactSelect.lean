import Ternary.ReefMatrixLocate

/-! One height controlling both the remaining error and the dimension. -/
namespace Ternary.ReefCompact
open Cycle Lift
set_option maxHeartbeats 9960000
set_option maxRecDepth 9966

open GroveBulk (Portal)
open Wrenlet (Built)
open ReefNumber (Yield)
open ReefPieces (price)
variable {k F A N h i j t d b r G L n m e c U T W C p q : Nat}
open ReefWindow (Window)
open ReefNotice (Target)
open ReefTest (base capital)
theorem select (B : Portal k F A) (u : 2≤A) (v : k=2*A) (w : F≤k)
    (n : Nat) : ∃ h, Target (A^h) n ∧ n≤capital B*base k F*(base k F)^h := by
  have e := ReefTest.size (show 0<k by omega) (GroveBulk.positive B)
  rcases ReefMatrix.locate (ReefTest.positive B) e n with m|⟨h,l,t⟩
  · have z := Nat.mul_le_mul_left (capital B) e
    refine ⟨0,ReefNotice.first n,?_⟩
    rw [Nat.pow_zero,Nat.mul_one]; omega
  refine ⟨h,ReefMatrix.ladder B u v w h n l,?_⟩
  rw [Nat.pow_succ,Nat.mul_comm _ (base k F),←Nat.mul_assoc] at t
  exact Nat.le_of_lt t

theorem power (t : W^p≤A^q) (l : n≤C*W^h) : n^p≤C^p*(A^h)^q := by
  apply Nat.le_trans (Nat.pow_le_pow_left l p)
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul A,Nat.mul_comm h p,Nat.mul_comm h q,
    Nat.pow_mul,Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t h)

end Ternary.ReefCompact
