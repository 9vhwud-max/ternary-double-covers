import Ternary.SorrelOrderBounds

/-! Natural powers of a rational multiplier. -/
namespace Ternary.SorrelOrder
open Cycle Lift
set_option maxHeartbeats 13710000
set_option maxRecDepth 13716

variable {a b c d : Rat} {m n : Nat}
theorem pAdd (x : Rat) (m n : Nat) : x^(m+n)=x^m*x^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ _ n,Rat.mul_assoc]

theorem pMul (x : Rat) (m n : Nat) : x^(m*n)=(x^m)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,pAdd,ih,Rat.pow_succ]

theorem mulP (x y : Rat) (n : Nat) : (x*y)^n=x^n*y^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Rat.pow_succ,ih]
    grind

theorem oneP (n : Nat) : (1:Rat)^n=1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Rat.pow_succ,ih,Rat.mul_one]

theorem pOne (ha : 1≤a) (n : Nat) : 1≤a^n := by
  simpa only [oneP] using powerLe (by decide : (0:Rat)≤1) ha n

theorem pMono (ha : 1≤a) (t : m≤n) : a^m≤a^n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le t
  rw [pAdd]
  simpa only [Rat.mul_one] using
    Rat.mul_le_mul_of_nonneg_left (pOne ha j)
      (Rat.pow_nonneg (Rat.le_trans (by decide : (0:Rat)≤1) ha) (n:=m))

end Ternary.SorrelOrder
