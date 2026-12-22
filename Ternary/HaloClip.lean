import Ternary.HaloClipCommon
import Ternary.HaloClipVariance

/-! Explicit finite thresholds for covariance at the 17/29 cutoff. -/
namespace Ternary.HaloClip
open Lower Chart DawnMix EmberPattern FlarePick
set_option maxHeartbeats 3400000
variable {d : Nat} {A M : List (Box (d+3))}

theorem envelope (lo : Floor (d+2)) (h : Mixed A M) (p : Pairs A) (y : Nat) :
    (2^46)^(d/29)*(71280*y*d*2^d) ≤
      (2^46)^(d/29)*(8960*y*d*(A.length+M.length)+(14616*d+25984+4360*y*y)*2^d) +
      99840*y*d*(3^29)^(d/29)*2^d := by
  have := Nat.mul_le_mul_left ((2^46)^(d/29)) (clipped lo h p y)
  have := Nat.mul_le_mul_left (1920*y*d) (weightedBound h)
  grind

theorem beyond (lo : Floor (d+2)) (h : Mixed A M) (p : Pairs A)
    (big : 111111 ≤ d) : 159*2^(d+3) < 160*(A.length+M.length) := by
  have a := clipped lo h p 610
  have b := Nat.mul_le_mul_left (1920*610*d) (rareBound h (by omega))
  have e := Nat.mul_le_mul_right (2^d) big
  have f := Nat.two_pow_pos d
  rw [Nat.pow_add]
  apply Nat.lt_of_mul_lt_mul_left (a:=34160*d)
  grind

theorem ninetyNineFour (lo : Floor (d+2)) (h : Mixed A M) (p : Pairs A)
    (big : 283000 ≤ d) : 497*2^(d+3) ≤ 500*(A.length+M.length) := by
  have a := clipped lo h p 974
  have b := Nat.mul_le_mul_left (1920*974*d) (rareBound h (by omega))
  have e := Nat.mul_le_mul_right (2^d) big
  rw [Nat.pow_add]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8960*974*d by omega)
  grind

theorem anyPrefix (lo : Floor (d+2)) (h : Mixed A M) (big : 65536 ≤ d)
    (budget : Gale.shortage A M ≤ 4^d) :
    63*2^d ≤ 8*(A.length+M.length) := by
  have a := general lo h 460
  have b := Nat.mul_le_mul_left (1920*460*d*2^d) (rareBound h (by omega))
  have c := Nat.mul_le_mul_left (400*460*d) budget
  have e := Nat.mul_le_mul_right (4^d) big
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at a c e
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 7360*460*d*2^d from
    Nat.mul_pos (by omega) (Nat.two_pow_pos d))
  grind

end Ternary.HaloClip
