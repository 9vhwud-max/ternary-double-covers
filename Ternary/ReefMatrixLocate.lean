import Ternary.ReefMatrixLadder

/-! Locating any positive dimension relative to geometric scales. -/
namespace Ternary.ReefMatrix
open Cycle Lift
set_option maxHeartbeats 9950000
set_option maxRecDepth 9956

open GroveBulk (Portal)
open Wrenlet (Built)
open ReefNumber (Yield)
open ReefPieces (price)
variable {k F A N h i j t d b r G L n m e c U T W C p q : Nat}
open ReefWindow (Window)
open ReefNotice (Target)
open ReefTest (base capital)
theorem locate (p : 0<C) (q : 2≤W) (n : Nat) :
    n<C ∨ ∃ h : Nat, C*W^h≤n ∧ n<C*W^(h+1) := by
  have step (h : Nat) : C*W^h<C*W^(h+1) := by
    have e : 0<C*W^h := Nat.mul_pos p (Nat.pow_pos (by omega))
    have j := Nat.mul_le_mul_left (C*W^h) q
    rw [Nat.pow_succ,←Nat.mul_assoc]; omega
  induction n with
  | zero => exact .inl p
  | succ n ih =>
    rcases ih with l|⟨h,u,v⟩
    · by_cases a : n+1<C
      · exact .inl a
      have t := step 0
      rw [Nat.pow_zero,Nat.mul_one] at t
      exact .inr ⟨0,by simpa using Nat.le_of_not_lt a,by omega⟩
    by_cases a : n+1<C*W^(h+1)
    · exact .inr ⟨h,by omega,a⟩
    have t := step (h+1)
    exact .inr ⟨h+1,by omega,by omega⟩

end Ternary.ReefMatrix
