import Ternary.DrakeSlope

/-! An elementary ninefold bound outside the range of monotonicity. -/
namespace Ternary.Drake
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)}
private theorem cubic (N j : Nat) (hj : j ≤ N) :
    N^2*(N+1)^j ≤ (N^2+j*N+j^2)*N^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hm := Nat.mul_le_mul_right (N+1) (ih (by omega))
    have hf : (N^2+j*N+j^2)*(N+1) ≤ (N^2+(j+1)*N+(j+1)^2)*N := by
      have := Nat.mul_le_mul_left j hj
      grind
    have hh := Nat.mul_le_mul_right (N^j) hf
    rw [Nat.pow_succ (N+1) j,Nat.pow_succ N j]
    grind

theorem nine_times (N j : Nat) (hp : 0<N) (hj : j≤N) :
    (N+2)^j ≤ 9*N^j := by
  have hu : (N+1)^j ≤ 3*N^j := by
    have hf : N^2+j*N+j^2 ≤ 3*N^2 := by
      have := Nat.mul_le_mul_right N hj
      have := Nat.pow_le_pow_left hj 2
      grind
    have := Nat.mul_le_mul_right (N^j) hf
    apply Nat.le_of_mul_le_mul_left _ (show 0<N^2 from Nat.pow_pos hp)
    have := cubic N j hj
    grind
  have hm := Nat.pow_le_pow_left (show (N+2)*N ≤ (N+1)^2 by grind) j
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm 2 j, Nat.pow_mul] at hm
  have hs := Nat.pow_le_pow_left hu 2
  apply Nat.le_of_mul_le_mul_right _ (show 0<N^j from Nat.pow_pos hp)
  grind

theorem short_end {d k : Nat} (hd : 1000 ≤ d) (hk : k ≤ 65) :
    (d+37)*Z d k ≤ 36*(d+29)*d*(d+40)*(d+31)^d := by
  have ha : 9*(d+37)*G d k ≤ 36*(d+29)*d*(d+40) := by
    have hu : G d k ≤ G d 65 := by
      have := Nat.pow_le_pow_left hk 2
      unfold G
      grind
    have := Nat.mul_le_mul_left (9*(d+37)) hu
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hd
    unfold G at *
    grind
  have hb : (d+29)^k*(d+33)^(d-k) ≤ 9*(d+31)^d := by
    have := Nat.mul_le_mul_right ((d+33)^(d-k))
      (Nat.pow_le_pow_left (show d+29 ≤ d+33 by omega) k)
    rw [← Nat.pow_add, Nat.add_sub_of_le (show k≤d by omega)] at this
    exact Nat.le_trans this (nine_times (d+31) d (by omega) (by omega))
  have := Nat.mul_le_mul_left ((d+37)*G d k) hb
  have := Nat.mul_le_mul_right ((d+31)^d) ha
  unfold Z
  grind

end Ternary.Drake
