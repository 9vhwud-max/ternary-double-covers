import Ternary.Score
import Ternary.Routing
import Ternary.SquareEnvelope

/-! A discrete strengthening of the original Appendix D. -/
namespace Ternary
open Lower Chart

/-- The leading coefficient is 291/16 = 18.1875. -/
theorem square_sharp {d : Nat} {L : List (Box d)} (h : Double L) :
    291 * 2^d ≤ 16*(d+14)*L.length := by
  let P := d+12
  let Q := d+8
  let C := 2304*(d+1)*Q*(P+3*Q)^d
  have hpos : 0 < C := Nat.mul_pos (Nat.mul_pos (by omega) (by unfold Q; omega))
    (Nat.pow_pos (by unfold P Q; omega))
  have h₁ := Nat.mul_le_mul_left (2^d) (square_weights P Q h (route P Q h))
  rw [← Chart.total_scale] at h₁
  have h₂ := Chart.total_le L _ (fun _ => 36864*(d+1)*Q*(d+14)*(P+3*Q)^d)
    (fun b _ => Nat.le_trans (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm)
      (SquareEnvelope.weight_bound (pairs_le b)))
  rw [Chart.total_const] at h₂
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    _ = 2^d*(670464*(d+1)*Q*(P+3*Q)^d) := by unfold C; grind
    _ ≤ _ := Nat.le_trans h₁ h₂
    _ = _ := by unfold C; grind

/-- The exact statement of Appendix D of the earlier manuscript. -/
theorem appendix_D {d : Nat} {L : List (Box d)} (h : Double L) :
    3240*2^d ≤ (179*d+2582)*L.length := by
  have hh := square_sharp h
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc 16 d] at hh
  rw [Nat.add_mul, Nat.mul_assoc 179 d]
  omega
end Ternary
