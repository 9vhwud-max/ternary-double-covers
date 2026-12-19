import Ternary.GramPeak
import Ternary.GramEnvelope
import Ternary.Gram
import Ternary.Tower

/-! A second-moment estimate using several translated patterns at once. -/
namespace Ternary
open Lower Chart

theorem gram_bound {d : Nat} {L : List (Box d)} (h : Double L) :
    297*2^d ≤ 4*(4*d+57)*L.length := by
  let P := d+12
  let Q := d+8
  let C := 4608*(d+1)*Q*(P+3*Q)^d
  have hpos : 0 < C := Nat.mul_pos (Nat.mul_pos (by omega) (by unfold Q; omega))
    (Nat.pow_pos (by unfold P Q; omega))
  have flags : GramPeak.GramEstimate P Q L := fun _ hb => Cube.gram_walk _ L P Q hb
  have h₁ := Nat.mul_le_mul_left (2^d) (GramPeak.peak_weights P Q h flags)
  rw [← Chart.total_scale] at h₁
  unfold GramPeak.cap at h₁
  have h₂ := Chart.total_le L _ (fun _ => 18432*(d+1)*Q*(4*d+57)*(P+3*Q)^d)
      (fun b _ => Nat.le_trans (Nat.le_of_eq (by
        show 2^d * ((684288*(d+1)*Q + P*(2*max ((96*(d+1)+192*pairs b+134)^2)
          (90288*pairs b^2))) * ((2*Q)^pairs b * (P+Q)^(d-pairs b))) =
          2 * 2^d * (342144*(d+1)*Q + P*max ((96*(d+1)+192*pairs b+134)^2)
          (90288*pairs b^2)) * ((2*Q)^pairs b * (P+Q)^(d-pairs b))
        grind)) (GramEnvelope.weight_bound (pairs_le b)))
  rw [Chart.total_const] at h₂
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    _ = 2^d*(1368576*(d+1)*Q*(P+3*Q)^d) := by unfold C; grind
    _ ≤ _ := Nat.le_trans h₁ h₂
    _ = _ := by unfold C; grind

/-- Exact crossover of the two unrounded uniform lower bounds. -/
theorem gram_crossover (d : Nat) :
    147*(4*(4*d+57)) < 297*(8*(d+14)) ↔ 11 ≤ d := by omega

namespace Chart.Relax

private theorem large {d : Nat} (hd : 14 ≤ d) :
    4*(4*d+57)*(d+1) ≤ 2^d := by
  induction hd with
  | refl => decide
  | @step n hn ih =>
    rw [Nat.pow_succ]
    have := Nat.mul_le_mul_left n hn
    grind

theorem gram_separation {d b U B : Nat} (hd : 424 ≤ d)
    (p : Price d (fun _ => U) B) (strict : (b-1)*U < B)
    {L : List (Box d)} (h : Double L) : b < L.length := by
  have low := Nat.mul_le_mul_left (d+1) (gram_bound h)
  have high := Nat.mul_lt_mul_of_pos_left (tower_ceiling p strict)
    (show 0 < 4*(4*d+57) by omega)
  have gap := Nat.mul_le_mul_right (2^d)
    (show 72*(4*d+57)+1 ≤ 297*(d+1) by omega)
  have extra := large (d := d) (by omega)
  apply Nat.lt_of_mul_lt_mul_left (a := 4*(4*d+57)*(d+1))
  have := Nat.mul_le_mul_left (4*(4*d+57)*(d+1)) (show b ≤ b-1+1 by omega)
  grind

end Chart.Relax
end Ternary
