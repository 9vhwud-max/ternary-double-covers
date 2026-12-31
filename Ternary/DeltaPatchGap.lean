import Ternary.DeltaPatchHeight

/-! Uniform integer separation without asymptotic preconditions. -/
namespace Ternary.DeltaPatch
open Cycle Lift
set_option maxHeartbeats 10110000
set_option maxRecDepth 10116

variable {p q h n : Nat}
theorem capacity (p : Nat) :
    2*2^(levels p+1)*(levels p+2) ≤ 2^(levels p+(p+8)) := by
  have u := Nat.mul_le_mul_left (2*2^(levels p+1)) (fit p)
  apply Nat.le_trans u
  rw [show 2*2^(levels p+1)=2^(levels p+2) by
    rw [Nat.pow_succ 2 (levels p+1),Nat.mul_comm],←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem gap (v : p<q) :
    (2*2^(levels p+1)*(levels p+2))^p≤(2^levels p)^q := by
  apply Nat.le_trans (Nat.pow_le_pow_left (capacity p) p)
  rw [←Nat.pow_mul,←Nat.pow_mul,Nat.add_mul,Nat.mul_comm (p+8)]
  apply Nat.pow_le_pow_right (by decide)
  have z := Nat.mul_le_mul_left (levels p) v
  rw [Nat.mul_succ] at z
  have t := room p
  omega

end Ternary.DeltaPatch
