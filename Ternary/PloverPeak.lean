import Ternary.PloverFlow

/-! Two elementary moment envelopes for the weighted rank distribution. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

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

def curve (d k : Nat) := d^k * (d+2)^(d-k)

theorem short (d k : Nat) (hk : k≤d) :
    curve d k ≤ 3*(d+1)^d := by
  have hf : (d+1)^2 + d*(d+1)+d^2 ≤ 3*(d+1)^2 := by grind
  have hb := Nat.mul_le_mul_right ((d+1)^d) hf
  have hg := cubic (d+1) d (by omega)
  have hu : (d+2)^d ≤ 3*(d+1)^d := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<(d+1)^2 from Nat.pow_pos (by omega))
    grind
  unfold curve
  apply Nat.le_trans _ hu
  have hh := Nat.mul_le_mul_right ((d+2)^(d-k)) (Nat.pow_le_pow_left (show d≤d+2 by omega) k)
  rwa [←Nat.pow_add,Nat.add_sub_of_le hk] at hh

private theorem lower (d n : Nat) : (d+n)*d^n ≤ d*(d+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Nat.mul_le_mul_right (d+1) ih
    rw [Nat.pow_succ,Nat.pow_succ]
    grind

private theorem upper (d n : Nat) : d*(d+2)^n ≤ d*(d+1)^n + n*(d+2)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Nat.mul_le_mul_right (d+1) ih
    rw [Nat.pow_succ,Nat.pow_succ]
    grind

private theorem pair (d r : Nat) : d^r*(d+2)^r ≤ (d+1)^(2*r) := by
  rw [← Nat.mul_pow,Nat.pow_mul]
  exact Nat.pow_le_pow_left (by grind) r

theorem slope (d k : Nat) (hk : k≤d) : 2*k*curve d k ≤ d*(d+1)^d := by
  unfold curve
  rcases Nat.le_total (2*k) d with h|h
  · obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le h
    have he : 2*k*(d+2)^n ≤ d*(d+1)^n := by
      have ht := upper d n
      have hh := congrArg (fun x => x*(d+2)^n) hn
      grind
    have := Nat.mul_le_mul he (pair d k)
    rw [show d-k=k+n by omega,Nat.pow_add]
    rw [show (d+1)^d=(d+1)^(2*k)*(d+1)^n by rw [←Nat.pow_add,←hn]]
    grind
  · let j := d-k
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show j≤k by unfold j; omega)
    have he : d=2*j+n := by unfold j at *; omega
    have ht := Nat.mul_le_mul (lower d n) (pair d j)
    have hh : (d+1)^d=(d+1)^(2*j)*(d+1)^n := by rw [←Nat.pow_add,←he]
    rw [hh,show 2*k=d+n by unfold j at *; omega,show d^k=d^j*d^n by rw [←Nat.pow_add,←hn]]
    change (d+n)*(d^j*d^n*(d+2)^j) ≤ _
    grind

end Ternary.Plover
