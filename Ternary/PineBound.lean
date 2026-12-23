import Ternary.PineEnvelope
import Ternary.Tower

/-! An unconditional leading constant of nineteen, with all finite corrections included. -/
namespace Ternary.Chart.Pine
open Lower Cube
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)}

theorem envelope {d k : Nat} (hk : k ≤ d) :
    price d k * (d+15)^k * (d+17)^(d-k) ≤ limit d * (d+16)^d := by
  rcases Nat.le_total d (2*k) with he|he
  · let r := d-k
    let n := k-r
    have hd : 2*r+n=d := by unfold n r; omega
    have h := right_power r n
    dsimp only at h
    rw [hd,show r+n=k by unfold n r; omega] at h
    have hp : price d k * (d+15)^n * ((d+15)*(d+17)) ≤
        limit d * (d+16)^n * ((d+15)*(d+17)+r) := by
      unfold factor at h
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))
    have hz := pine_paired (q:=d+15) (r:=r) (by omega) hp
    rw [Nat.mul_pow,show d+15+2=d+17 by rfl,show d+15+1=d+16 by rfl] at hz
    rw [show (d+15)^k = (d+15)^r*(d+15)^n by rw [← Nat.pow_add]; congr 1; unfold n r; omega,
        show (d+16)^d = (d+16)^(2*r)*(d+16)^n by rw [← Nat.pow_add,hd]]
    exact Nat.le_trans (Nat.le_of_eq (by unfold r; ac_rfl)) (Nat.le_trans hz (Nat.le_of_eq (by ac_rfl)))
  · let n := d-2*k
    have hd : 2*k+n=d := by unfold n; omega
    have h := left_power k n
    dsimp only at h
    rw [hd] at h
    have hp : price d k * (d+17)^n * ((d+15)*(d+17)) ≤
        limit d * (d+16)^n * ((d+15)*(d+17)+k) := by
      unfold factor at h
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))
    have hz := pine_paired (q:=d+15) (r:=k) (by omega) hp
    rw [Nat.mul_pow,show d+15+2=d+17 by rfl,show d+15+1=d+16 by rfl] at hz
    rw [show (d+17)^(d-k) = (d+17)^k*(d+17)^n by rw [← Nat.pow_add]; congr 1; omega,
        show (d+16)^d = (d+16)^(2*k)*(d+16)^n by rw [← Nat.pow_add,hd]]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hz (Nat.le_of_eq (by ac_rfl)))

theorem weight_bound {d k : Nat} (hk : k ≤ d) :
    2^d * (price d k * ((2*(d+15))^k * ((d+19)+(d+15))^(d-k))) ≤
      limit d * ((d+19)+3*(d+15))^d := by
  have h := Nat.mul_le_mul_left (2^d*2^d) (envelope hk)
  have hx : 2^k * 2^(d-k) = 2^d := by rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  rw [show (d+19)+(d+15)=2*(d+17) by omega,show (d+19)+3*(d+15)=2*2*(d+16) by omega,
      Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
  calc
    _ = (2^d*(2^k*2^(d-k))) *
        (price d k * (d+15)^k * (d+17)^(d-k)) := by ac_rfl
    _ ≤ (2^d*2^d) * (limit d * (d+16)^d) := by rw [hx]; exact h
    _ = _ := by ac_rfl

end Ternary.Chart.Pine

namespace Ternary
open Lower Chart

/-- No assumptions on active axes, supports, or the intersection graph. -/
theorem pine_bound {d : Nat} {L : List (Box d)} (h : Double L) :
    57*2^d ≤ (3*d+44)*L.length := by
  let C := 2160*(d+5)*(d+15)*((d+19)+3*(d+15))^d
  have hpos : 0 < C := Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
    (Nat.pow_pos (by omega))
  have h₁ := Nat.mul_le_mul_left (2^d) (Pine.weighted (d+5) (d+19) (d+15) h)
  rw [← Chart.total_scale] at h₁
  have h₂ := Chart.total_le L _ _ (fun b _ => Pine.weight_bound (d:=d) (pairs_le b))
  rw [Chart.total_const] at h₂
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    _ = 2^d * (123120*(d+5)*(d+15)*((d+19)+3*(d+15))^d) := by unfold C; grind
    _ ≤ _ := Nat.le_trans h₁ h₂
    _ = _ := by unfold C Pine.limit; grind

theorem pine_stronger (d : Nat) (hd : 6 ≤ d) :
    576*(3*d+44) < 57*(31*d+441) := by omega

theorem pine_crossover (d : Nat) (hd : 246 ≤ d) :
    18*(3*d+44) < 57*(d+1) := by omega

namespace Chart.Relax

private theorem large {d : Nat} (hd : 14 ≤ d) :
    (3*d+44)*(d+1) ≤ 2^d := by
  induction hd with
  | refl => decide
  | @step n hn ih =>
    rw [Nat.pow_succ]
    have := Nat.mul_le_mul_left n hn
    grind

theorem pine_separation {d b U B : Nat} (hd : 246 ≤ d)
    (p : Price d (fun _ => U) B) (strict : (b-1)*U < B)
    {L : List (Box d)} (h : Double L) : b < L.length := by
  have low := Nat.mul_le_mul_left (d+1) (pine_bound h)
  have high := Nat.mul_lt_mul_of_pos_left (tower_ceiling p strict)
    (show 0 < (3*d+44) by omega)
  have gap := Nat.mul_le_mul_right (2^d)
    (show 18*(3*d+44)+1 ≤ 57*(d+1) by omega)
  have extra := large (d := d) (by omega)
  apply Nat.lt_of_mul_lt_mul_left (a := (3*d+44)*(d+1))
  have := Nat.mul_le_mul_left ((3*d+44)*(d+1)) (show b ≤ b-1+1 by omega)
  grind

end Chart.Relax
end Ternary
