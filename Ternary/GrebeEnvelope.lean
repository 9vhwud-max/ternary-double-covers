import Ternary.GrebePeak

/-! A single bound covering the tail and the central region. -/
namespace Ternary.Grebe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
def cap (d : Nat) := 36*(d+11)*(d*(d+13)+78)*(d+15)*(d+26)

theorem short_end {d k : Nat} (hd : 410 ≤ d) (hk : k ≤ 40) :
    (d+19)*(d+13)*Z d k ≤ cap d*(d+13)^d := by
  have ha : 9*(d+19)*(d+13)*G d k ≤ cap d := by
    have hu : G d k ≤ G d 40 := by
      obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hk
      conv => rhs; rw [hs]
      unfold G
      grind
    have := Nat.mul_le_mul_left (9*(d+19)*(d+13)) hu
    have hz : 9*(d+19)*(d+13)*G d 40 ≤ cap d := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hd
      unfold G cap
      grind
    exact Nat.le_trans this hz
  have hb : (d+11)^k*(d+15)^(d-k) ≤ 9*(d+13)^d := by
    have := Nat.mul_le_mul_right ((d+15)^(d-k))
      (Nat.pow_le_pow_left (show d+11 ≤ d+15 by omega) k)
    rw [← Nat.pow_add, Nat.add_sub_of_le (show k≤d by omega)] at this
    exact Nat.le_trans this (Drake.nine_times (d+13) d (by omega) (by omega))
  have := Nat.mul_le_mul_left ((d+19)*(d+13)*G d k) hb
  have := Nat.mul_le_mul_right ((d+13)^d) ha
  unfold Z
  grind

theorem numerics (d : Nat) (hd : 410≤d) :
    (d+19)*top d*(d+13)^3 ≤ cap d*((d+13)^2+4*(d/2)) := by
  have hm := Nat.mul_le_mul_left (cap d) (show 2*d ≤ 4*(d/2)+2 by omega)
  have he : (d+19)*top d*(d+13)^3 + 2*cap d ≤ cap d*((d+13)^2+2*d) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hd
    unfold top cap
    grind
  grind

theorem envelope (d k : Nat) (hd : 410 ≤ d) (hk : k ≤ d) :
    (d+19)*(d+13)*Z d k ≤ cap d*(d+13)^d := by
  rcases Nat.le_total k 40 with h | h
  · exact short_end hd h
  have := Nat.mul_le_mul_left ((d+19)*(d+13)) (peak d hd)
  have := Nat.mul_le_mul_right ((d+13)^d) (numerics d hd)
  have := Nat.mul_le_mul_left ((d+19)*(d+13)*((d+13)^2+4*(d/2))) (max_at_half hd h hk)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (d+13)^2+4*(d/2) from
    Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (Nat.le_add_right _ _))
  grind

end Ternary.Grebe
