import Ternary.TraceBandThin

/-! Rational inequalities for positive and signed moments. -/
namespace Ternary.SorrelOrder
open Cycle Lift
set_option maxHeartbeats 13710000
set_option maxRecDepth 13716

variable {a b c d : Rat} {m n : Nat}
theorem addLe (h : a≤b) (k : c≤d) : a+c≤b+d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h) (Rat.add_le_add_left.mpr k)

theorem mulLe (h : a≤b) (k : c≤d) (p : 0≤c) (q : 0≤b) : a*c≤b*d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h p) (Rat.mul_le_mul_of_nonneg_left k q)

theorem square (x : Rat) : 0≤x^2 := by
  rcases Rat.nonneg_total x with h|h
  · simpa only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using Rat.mul_nonneg h h
  have t := Rat.mul_nonneg h h
  rw [show -x * -x=x^2 by grind] at t
  exact t

theorem powerLe (p : 0≤a) (h : a≤b) (n : Nat) : a^n ≤ b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact mulLe ih h p (Rat.pow_nonneg (Rat.le_trans p h))

theorem toPower (_p : 0≤a) (h : a^2≤b^2) (q : 0≤b) : a≤b := by
  by_cases t : a≤b
  · exact t
  have u := Rat.not_le.mp t
  have j := Rat.mul_lt_mul_of_pos_left u (show 0<a by grind)
  have k := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt u) q
  rw [Rat.pow_succ,Rat.pow_one,Rat.pow_succ,Rat.pow_one] at h
  grind

end Ternary.SorrelOrder
