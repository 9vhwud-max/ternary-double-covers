import Ternary.ShrikePeak
import Ternary.DrakeTail

/-! A single finite correction, covering also the low ranks. -/
namespace Ternary.Shrike
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
def ceiling (d : Nat) := 9*(d+73)*(d*(d+75)+450)*(d+80)

theorem short_end {d k : Nat} (hd : 2000 ≤ d) (hk : k ≤ 128) (hk' : k≤d) :
    2*(d+81)*(d+75)*Z d k ≤ ceiling d*(d+75)^d := by
  have ha : 18*(d+81)*(d+75)*G d k ≤ ceiling d := by
    have hu : G d k ≤ 18*128^2+352*d+2430 := by
      have := Nat.pow_le_pow_left hk 2
      unfold G
      omega
    have := Nat.mul_le_mul_left (18*(d+81)*(d+75)) hu
    have hz : 18*(d+81)*(d+75)*(18*128^2+352*d+2430) ≤ ceiling d := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hd
      unfold ceiling
      grind
    exact Nat.le_trans this hz
  have hb : (d+73)^k*(d+77)^(d-k) ≤ 9*(d+75)^d := by
    have := Nat.mul_le_mul_right ((d+77)^(d-k))
      (Nat.pow_le_pow_left (show d+73 ≤ d+77 by omega) k)
    rw [← Nat.pow_add, Nat.add_sub_of_le hk'] at this
    exact Nat.le_trans this (Drake.nine_times (d+75) d (by omega) (by omega))
  have := Nat.mul_le_mul_left (2*(d+81)*(d+75)*G d k) hb
  have := Nat.mul_le_mul_right ((d+75)^d) ha
  unfold Z
  grind

theorem envelope (d k : Nat) (hd : 2000 ≤ d) (hk : k ≤ d) :
    2*(d+81)*(d+75)*Z d k ≤ ceiling d*(d+75)^d := by
  rcases Nat.le_total k 128 with h|h
  · exact short_end hd h hk
  have hm : (d+81)*(d+75)*top d ≤ ceiling d := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hd
    unfold top ceiling
    grind
  have := Nat.mul_le_mul_right ((d+75)^d) hm
  have := Nat.mul_le_mul_left ((d+81)*(d+75)) (peak d k hd h hk)
  grind

end Ternary.Shrike
