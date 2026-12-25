import Ternary.DrakeTail

/-! Saving at the midpoint, with the odd dimension corrected before rounding. -/
namespace Ternary.Drake
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)}
def top (d : Nat) := 36*d^2+1202*d+5220

private theorem trade (d r : Nat) :
    ((d+31)^2+4*r)*((d+29)*(d+33))^r ≤ (d+31)^2*((d+31)^2)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hb : ((d+31)^2+4*(r+1))*((d+29)*(d+33)) ≤
        (d+31)^2*((d+31)^2+4*r) := by grind
    have := Nat.mul_le_mul_right (((d+29)*(d+33))^r) hb
    have := Nat.mul_le_mul_left ((d+31)^2) ih
    rw [Nat.pow_succ _ r,Nat.pow_succ _ r]
    grind

private theorem half_even (d r : Nat) (h : d=2*r) :
    ((d+31)^2+4*r)*Z d r ≤ top d*(d+31)^2*(d+31)^d := by
  have he : G d r = top d := by subst d; unfold G top; grind
  have := Nat.mul_le_mul_left (top d) (trade d r)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← h] at this
  unfold Z
  rw [he,show d-r=r by omega]
  grind

private theorem half_odd (d r : Nat) (hd : 1000≤d) (h : d=2*r+1) :
    ((d+31)^2+4*r)*Z d r ≤ top d*(d+31)^2*(d+31)^d := by
  have he : G d r * (d+33) ≤ top d * (d+31) := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 499≤r by omega)
    subst d
    unfold G top
    grind
  have hb := Nat.mul_le_mul_left (((d+31)^2+4*r)*((d+29)*(d+33))^r) he
  have hu := Nat.mul_le_mul_left (top d*(d+31)) (trade d r)
  rw [Nat.mul_pow, ← Nat.pow_mul] at hu
  rw [Nat.mul_pow] at hb
  have hv : (d+31)^d = (d+31)^(2*r)*(d+31) := by
    conv => lhs; arg 2; rw [h]
    rw [Nat.pow_succ]
  unfold Z
  rw [hv,show d-r=r+1 by omega,Nat.pow_succ (d+33)]
  grind

theorem peak (d : Nat) (hd : 1000≤d) :
    ((d+31)^2+4*(d/2))*Z d (d/2) ≤ top d*(d+31)^2*(d+31)^d := by
  rcases (show d=2*(d/2) ∨ d=2*(d/2)+1 by omega) with h|h
  · exact half_even d _ h
  · exact half_odd d _ hd h

end Ternary.Drake
