import Ternary.Peak
import Ternary.PeakEnvelope
import Ternary.FlagDiag

/-! Improved lower bound using a positive square from pairs of edge flags. -/
namespace Ternary
open Lower Chart

theorem flag_bound {d : Nat} {L : List (Box d)} (h : Double L) :
    147*2^d ≤ 8*(d+14)*L.length := by
  let P := d+12
  let Q := d+8
  let C := 4608*(d+1)*Q*(P+3*Q)^d
  have hpos : 0 < C := Nat.mul_pos (Nat.mul_pos (by omega) (by unfold Q; omega))
    (Nat.pow_pos (by unfold P Q; omega))
  have flags : Peak.FlagEstimate P Q L := fun _ hb => Cube.flag_diag L P Q hb
  have h₁ := Nat.mul_le_mul_left (2^d) (Peak.peak_weights P Q h flags)
  rw [← Chart.total_scale] at h₁
  unfold Peak.cap at h₁
  have h₂ := Chart.total_le L _ (fun _ => 36864*(d+1)*Q*(d+14)*(P+3*Q)^d)
    (fun b _ => Nat.le_trans (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm)
      (PeakEnvelope.weight_bound (pairs_le b)))
  rw [Chart.total_const] at h₂
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    _ = 2^d*(677376*(d+1)*Q*(P+3*Q)^d) := by unfold C; grind
    _ ≤ _ := Nat.le_trans h₁ h₂
    _ = _ := by unfold C; grind

end Ternary
