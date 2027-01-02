import Ternary.JasmineRoundingCeiling

/-! One shared choice fits the exponential window estimate. -/
namespace Ternary.JasmineRounding
open Cycle Lift
set_option maxHeartbeats 19250000
set_option maxRecDepth 19256

variable {q n j c r D : Nat}
theorem fit (p : 0<q) (z : 0<j) (h : (12*q)^2*j≤n) :
    ∃ r : Nat, 0<r ∧ n≤j*r^2 ∧ 12*q*j*r≤n+12*q*j := by
  have u := Nat.mul_pos (Nat.mul_pos (by decide : 0<12) p) z
  let r := high n (12*q*j)
  obtain ⟨a,b,d⟩ := bounds u n
  have k : (12*q*j)*(12*q)≤(12*q*j)*r :=
    Nat.le_trans (Nat.le_of_eq (by rw [Nat.pow_two]; ac_rfl)) (Nat.le_trans h b)
  have x := Nat.le_of_mul_le_mul_left k u
  refine ⟨r,a,Nat.le_trans b ?_,d⟩
  have e := Nat.mul_le_mul_right (j*r) x
  rw [Nat.pow_two]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans e (Nat.le_of_eq (by ac_rfl)))

end Ternary.JasmineRounding
