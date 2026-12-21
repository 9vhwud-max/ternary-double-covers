import Ternary.CometBuildBase

/-! A second-order geometric contraction, with integer constants. -/
namespace Ternary.CometBuild
open Cycle
set_option maxHeartbeats 2500000

private def quadratic (A x : Nat) := 2*A*A+2*A*x+x*x

private theorem decay {A a c : Nat} (h : a+c=A) (t : Nat) :
    quadratic A (t*a)*c^t ≤ 2*A*A*A^t := by
  induction t with
  | zero => simp [quadratic]
  | succ t ih =>
    have e : quadratic A ((t+1)*a)*c ≤ quadratic A (t*a)*A := by
      calc
        _ ≤ quadratic A ((t+1)*a)*c + (A*a*a + (t+1)*(t+1)*a*a*a) := Nat.le_add_right _ _
        _ = _ := by unfold quadratic; rw [←h];grind
    rw [Nat.pow_succ c, Nat.pow_succ A]
    calc
      _ = (quadratic A ((t+1)*a)*c)*c^t := by ac_rfl
      _ ≤ (quadratic A (t*a)*A)*c^t := Nat.mul_le_mul_right _ e
      _ = quadratic A (t*a)*c^t*A := by ac_rfl
      _ ≤ 2*A*A*A^t*A := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

private theorem uniform {A a c t : Nat} (h : a+c=A) (hp : 0<A)
    (z : 9*A ≤ 10*(t*a)) : 461*c^t ≤ 200*A^t := by
  have u : 461*(A*A) ≤ 100*quadratic A (t*a) := by
    have b := Nat.mul_le_mul_left A z
    have d := Nat.mul_le_mul z z
    unfold quadratic; grind
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp hp)
  calc
    _ = 461*(A*A)*c^t := by ac_rfl
    _ ≤ 100*quadratic A (t*a)*c^t := Nat.mul_le_mul_right _ u
    _ = 100*(quadratic A (t*a)*c^t) := by ac_rfl
    _ ≤ 100*(2*A*A*A^t) := Nat.mul_le_mul_left _ (decay h t)
    _ = _ := by grind

def steps (k : Nat) := 2^k / (k+1)

theorem capacity (k : Nat) : (k+1)*steps k ≤ 2^k := Nat.mul_div_le _ _

private theorem enough (k : Nat) (p : 9 ≤ k) :
    9*2^(k+1) ≤ 10*(steps k*(2*k+1)) := by
  have m : 24*(k+1) ≤ 2^k := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le p
    clear p
    induction n with
    | zero => decide
    | succ i ih => rw [←Nat.add_assoc,Nat.pow_succ];omega
  have a : 2^k ≤ (k+1)*steps k+(k+1) := by
    have x := Nat.mod_add_div (2^k) (k+1)
    have y := Nat.mod_lt (2^k) (by omega : 0<k+1)
    unfold steps;omega
  have b := Nat.mul_le_mul_right (steps k) (show 19*(k+1) ≤ 10*(2*k+1) by omega)
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm (2*k+1)] at b
  rw [Nat.pow_succ]
  omega

theorem contraction {k c : Nat} (p : 6 ≤ k) (h : 2*k+1+c=2^(k+1)) :
    2*(2*k-1)*c^steps k ≤ (2*k-3)*(2^(k+1))^steps k := by
  by_cases m : 9 ≤ k
  · have u := uniform h (Nat.two_pow_pos _) (enough k m)
    have e : 200*(2*(2*k-1)) ≤ 461*(2*k-3) := by omega
    apply Nat.le_of_mul_le_mul_left _ (show 0<461 by decide)
    calc
      _ = 2*(2*k-1)*(461*c^steps k) := by ac_rfl
      _ ≤ 2*(2*k-1)*(200*(2^(k+1))^steps k) := Nat.mul_le_mul_left _ u
      _ = 200*(2*(2*k-1))*(2^(k+1))^steps k := by ac_rfl
      _ ≤ 461*(2*k-3)*(2^(k+1))^steps k := Nat.mul_le_mul_right _ e
      _ = _ := by ac_rfl
  rw [show c=2^(k+1)-(2*k+1) by omega]
  rcases (show k=6 ∨ k=7 ∨ k=8 by omega) with rfl|rfl|rfl <;> decide +kernel

end Ternary.CometBuild
