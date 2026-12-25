import Ternary.DrakePeak

/-! Global bound on each single-box contribution. -/
namespace Ternary.Drake
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)}
private theorem numerics (d : Nat) (hd : 1000≤d) :
    (d+37)*top d*(d+31)^2 ≤ 36*(d+29)*d*(d+40)*((d+31)^2+4*(d/2)) := by
  have hm := Nat.mul_le_mul_left (36*(d+29)*d*(d+40)) (show 2*d ≤ 4*(d/2)+2 by omega)
  have he : (d+37)*top d*(d+31)^2 + 36*(d+29)*d*(d+40)*2 ≤
      36*(d+29)*d*(d+40)*((d+31)^2+2*d) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hd
    unfold top
    grind
  grind

theorem envelope (d k : Nat) (hd : 1000 ≤ d) (hk : k ≤ d) :
    (d+37)*Z d k ≤ 36*(d+29)*d*(d+40)*(d+31)^d := by
  rcases Nat.le_total k 65 with h | h
  · exact short_end hd h
  have := Nat.mul_le_mul_left (d+37) (peak d hd)
  have := Nat.mul_le_mul_right ((d+31)^d) (numerics d hd)
  have := Nat.mul_le_mul_left ((d+37)*((d+31)^2+4*(d/2))) (max_at_half hd h hk)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (d+31)^2+4*(d/2) from
    Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (Nat.le_add_right _ _))
  grind

theorem envelope_scaled {d k P Q : Nat} (hd : 1000≤d) (hk : k≤d)
    (p : P=d+37) (q : Q=d+29) :
    P*((2*Q)^k*(G d k*(P+Q)^(d-k))) ≤ 36*Q*d*(d+40)*(2*(d+31))^d := by
  have := Nat.mul_le_mul_left (2^d) (envelope d k hd hk)
  unfold Z at this
  rw [show P+Q=2*(d+33) by omega,Nat.mul_pow,Nat.mul_pow 2 (d+33),Nat.mul_pow 2 (d+31)]
  have hp : 2^k * 2^(d-k) = 2^d := by rw [← Nat.pow_add,Nat.add_sub_of_le hk]
  subst P Q
  rw [← hp] at this ⊢
  grind

end Ternary.Drake
