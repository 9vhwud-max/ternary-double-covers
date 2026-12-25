import Ternary.ShrikeSlope

/-! Bound both central ranks without real logarithms. -/
namespace Ternary.Shrike
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
def top (d : Nat) := 9*d^2+641*d+4860

private theorem join (d r : Nat) :
    (d+73)^r*(d+77)^r ≤ (d+75)^(2*r) := by
  rw [← Nat.mul_pow,Nat.pow_mul]
  exact Nat.pow_le_pow_left (by grind) r

private theorem even (d r : Nat) (h : d=2*r) :
    2*Z d r ≤ top d*(d+75)^d := by
  have hv : 2*G d r = top d := by
    unfold G top
    rw [show d-r=r by omega,h]
    grind
  have hu := Nat.mul_le_mul_left (top d) (join d r)
  rw [←h] at hu
  unfold Z
  rw [show d-r=r by omega]
  rw [←hv] at hu ⊢
  grind

private theorem odd (d r : Nat) (hd : 2000≤d) (h : d=2*r+1) :
    2*Z d r ≤ top d*(d+75)^d ∧ 2*Z d (r+1) ≤ top d*(d+75)^d := by
  have he : 2*G d r * (d+77) ≤ top d * (d+75) := by
    unfold G top
    rw [show d-r=r+1 by omega,h]
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 999≤r by omega)
    grind
  have hf : 2*G d (r+1) * (d+73) ≤ top d * (d+75) := by
    unfold G top
    rw [show d-(r+1)=r by omega,h]
    grind
  have hb := Nat.mul_le_mul_left ((d+73)^r*(d+77)^r) he
  have hc := Nat.mul_le_mul_left ((d+73)^r*(d+77)^r) hf
  have hu := Nat.mul_le_mul_left (top d*(d+75)) (join d r)
  have hv : (d+75)^d = (d+75)^(2*r)*(d+75) := by
    conv => lhs; arg 2; rw [h]
    rw [Nat.pow_succ]
  unfold Z
  rw [hv,show d-r=r+1 by omega,show d-(r+1)=r by omega,
    Nat.pow_succ (d+77) r,Nat.pow_succ (d+73) r]
  constructor <;> grind

theorem peak (d k : Nat) (hd : 2000≤d) (ha : 128≤k) (hb : k≤d) :
    2*Z d k ≤ top d*(d+75)^d := by
  have hr := middle_rank hd ha hb
  rcases (show d=2*(d/2) ∨ d=2*(d/2)+1 by omega) with h|h
  · have := even d _ h
    rw [show (d+1)/2=d/2 by omega] at hr
    omega
  · have := odd d _ hd h
    rw [show (d+1)/2=d/2+1 by omega] at hr
    omega

end Ternary.Shrike
