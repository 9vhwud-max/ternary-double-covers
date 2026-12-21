import Ternary.CometPeak
import Ternary.CometEnvelope
import Ternary.Gram
import Ternary.Tower

/-! A sharper, unconditional Gram bound by retuning both prices. -/
namespace Ternary
open Lower Chart

theorem comet_bound {d : Nat} {L : List (Box d)} (h : Double L) :
    576*2^d ≤ (31*d+441)*L.length := by
  let P := d+12
  let Q := d+8
  let C := 8928*(d+1)*Q*(P+3*Q)^d
  have hpos : 0 < C := Nat.mul_pos (Nat.mul_pos (by omega) (by unfold Q; omega))
    (Nat.pow_pos (by unfold P Q; omega))
  have flags : CometPeak.GramEstimate P Q L := fun _ hb => Cube.gram_walk _ L P Q hb
  have h₁ := Nat.mul_le_mul_left (2^d) (CometPeak.peak_weights P Q h flags)
  rw [← Chart.total_scale] at h₁
  unfold CometPeak.cap at h₁
  have h₂ := Chart.total_le L _ (fun _ => 8928*(d+1)*Q*(31*d+441)*(P+3*Q)^d)
      (fun b _ => Nat.le_trans (Nat.le_of_eq (by
        show 2^d * ((2571264*(d+1)*Q + P*(8*max ((93*(d+1)+186*pairs b+131)^2)
          (87552*pairs b^2))) * ((2*Q)^pairs b * (P+Q)^(d-pairs b))) =
          8 * 2^d * (321408*(d+1)*Q + P*max ((93*(d+1)+186*pairs b+131)^2)
          (87552*pairs b^2)) * ((2*Q)^pairs b * (P+Q)^(d-pairs b))
        grind)) (CometEnvelope.weight_bound (pairs_le b)))
  rw [Chart.total_const] at h₂
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    _ = 2^d*(5142528*(d+1)*Q*(P+3*Q)^d) := by unfold C; grind
    _ ≤ _ := Nat.le_trans h₁ h₂
    _ = _ := by unfold C; grind

/-- Strict improvement before rounding, including small dimensions. -/
theorem comet_stronger (d : Nat) :
    297*(31*d+441) < 576*(16*d+228) := by omega

end Ternary
