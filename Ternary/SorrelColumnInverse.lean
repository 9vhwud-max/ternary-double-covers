import Ternary.SorrelColumnMonotone

/-! Positive reciprocals and powers. -/
namespace Ternary.SorrelColumn
open Cycle Lift
set_option maxHeartbeats 14350000
set_option maxRecDepth 14356

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelPanel (half halves)
variable {r t j : Nat} {z : Rat}
theorem invP (x : Rat) (n : Nat) : x⁻¹^n=(x^n)⁻¹ := by
  induction n with
  | zero => rw [Rat.pow_zero,Rat.pow_zero]; decide +kernel
  | succ n ih =>
    rw [Rat.pow_succ,ih,Rat.pow_succ,Rat.inv_mul_rev,Rat.mul_comm]

theorem invDown (p : 0<a) (h : a≤b) : b⁻¹≤a⁻¹ := by
  have z : 0<b := by grind
  apply Rat.le_of_mul_le_mul_left (c:=a) _ p
  rw [Rat.mul_inv_cancel _ (show a≠0 by grind)]
  have t := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr z))
  rw [Rat.mul_inv_cancel _ (show b≠0 by grind)] at t
  exact t

theorem invSmall (p : 1≤a) : a⁻¹≤1 := by
  have h := invDown (by decide : (0:Rat)<1) p
  rw [show (1:Rat)⁻¹=1 by decide +kernel] at h
  exact h

theorem cancelInv (p : 0<a) : a*a⁻¹=1 :=
  Rat.mul_inv_cancel _ (show a≠0 by grind)

end Ternary.SorrelColumn
