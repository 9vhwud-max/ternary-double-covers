import Ternary.GrebeSlope

/-! A product correction for the even and odd midpoints. -/
namespace Ternary.Grebe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
def top (d : Nat) := (d+15)*(36*d^2+703*d+7006)

private theorem trade (d r : Nat) :
    ((d+13)^2+4*r)*((d+11)*(d+15))^r ≤ (d+13)^2*((d+13)^2)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hb : ((d+13)^2+4*(r+1))*((d+11)*(d+15)) ≤
        (d+13)^2*((d+13)^2+4*r) := by grind
    have := Nat.mul_le_mul_right (((d+11)*(d+15))^r) hb
    have := Nat.mul_le_mul_left ((d+13)^2) ih
    rw [Nat.pow_succ _ r,Nat.pow_succ _ r]
    grind

private theorem half_even (d r : Nat) (h : d=2*r) :
    ((d+13)^2+4*r)*Z d r ≤ top d*(d+13)^2*(d+13)^d := by
  have he : G d r ≤ top d := by subst d; unfold G top; grind
  have hb := Nat.mul_le_mul_left (((d+13)^2+4*r)*((d+11)*(d+15))^r) he
  have ht := Nat.mul_le_mul_left (top d) (trade d r)
  rw [Nat.mul_pow] at hb
  rw [Nat.mul_pow, ← Nat.pow_mul, ← h] at ht
  unfold Z
  rw [show d-r=r by omega]
  grind

private theorem half_odd (d r : Nat) (hd : 410≤d) (h : d=2*r+1) :
    ((d+13)^2+4*r)*Z d r ≤ top d*(d+13)^2*(d+13)^d := by
  have he : G d r * (d+15) ≤ top d * (d+13) := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 204≤r by omega)
    subst d
    unfold G top
    grind
  have hb := Nat.mul_le_mul_left (((d+13)^2+4*r)*((d+11)*(d+15))^r) he
  have hu := Nat.mul_le_mul_left (top d*(d+13)) (trade d r)
  rw [Nat.mul_pow, ← Nat.pow_mul] at hu
  rw [Nat.mul_pow] at hb
  have hv : (d+13)^d = (d+13)^(2*r)*(d+13) := by
    conv => lhs; arg 2; rw [h]
    rw [Nat.pow_succ]
  unfold Z
  rw [hv,show d-r=r+1 by omega,Nat.pow_succ (d+15)]
  grind

theorem peak (d : Nat) (hd : 410≤d) :
    ((d+13)^2+4*(d/2))*Z d (d/2) ≤ top d*(d+13)^2*(d+13)^d := by
  rcases (show d=2*(d/2) ∨ d=2*(d/2)+1 by omega) with h|h
  · exact half_even d _ h
  · exact half_odd d _ hd h

end Ternary.Grebe
