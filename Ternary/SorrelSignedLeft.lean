import Ternary.SorrelSignedPeak

/-! Small arguments of the coefficient filter. -/
namespace Ternary.SorrelSigned
open Cycle Lift
set_option maxHeartbeats 14390000
set_option maxRecDepth 14396

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelPanel (half halves)
variable {r t j : Nat} {z : Rat}
open SorrelColumn
open SorrelRange (path pass)
open SorrelSample (middle)
theorem low (p : 0≤z) (q : z≤1) (m : Nat) :
    z^m*pass (96*m) (96*m) z≤cap^m := by
  by_cases h : z≤cap
  · have r := Rat.mul_le_mul_of_nonneg_left (SorrelRestriction.top p q (96*m) (96*m))
      (Rat.pow_nonneg (n:=m) p)
    rw [Rat.mul_one] at r
    exact Rat.le_trans r (powerLe p h m)
  have u := Rat.le_of_lt (Rat.not_le.mp h)
  have r := Rat.mul_le_mul_of_nonneg_right (pSmall p q m)
    (SorrelRange.unit p q (96*m) (96*m))
  rw [Rat.one_mul] at r
  apply Rat.le_trans r
  have t := middle (Rat.le_trans (by decide +kernel : half≤cap) u) (96*m)
  have b := Rat.mul_le_mul_of_nonneg_left t
    (Rat.pow_nonneg (n:=96*m) (show 0≤1-z by grind))
  rw [←mulP] at b
  apply Rat.le_trans b
  exact Rat.le_trans (powerLe (peak u q).1 (peak u q).2 _) (power m)

end Ternary.SorrelSigned
