import Ternary.SanderlingTensor

namespace Ternary.Sanderling
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Merganser
variable {d a b r t k : Nat} {U V f g : Weight d}

/-! Positive and negative exponentials of a Lipschitz function. -/

section
def Lip (f : Weight d) := ∀ (v : Window d) (i : Fin d) (z : Cut),
  gap (f v) (f (put v i z)) ≤ 1

def up (a b t : Nat) := (a+1)^t * a^(b-t)
def down (a b t : Nat) := up a b (b-t)
def norm (a b : Nat) := (a*(a+1))^b

theorem step (a t b : Nat) (ht : t+1≤b) :
    a*up a b (t+1) = (a+1)*up a b t := by
  unfold up
  rw [Nat.pow_succ, show b-t=b-(t+1)+1 by omega, Nat.pow_succ]
  grind

theorem move {x y : Nat} (hx : x≤b) (hy : y≤b) (h : gap x y≤1) :
    a*up a b x ≤ (a+1)*up a b y := by
  unfold gap at h
  rcases (show x=y ∨ x=y+1 ∨ y=x+1 by omega) with rfl|rfl|rfl
  · exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  · exact Nat.le_of_eq (step a y b hx)
  · have := step a x b hy
    have := Nat.zero_le (up a b x)
    have := Nat.zero_le (up a b (x+1))
    grind

theorem same (a : Nat) {x : Nat} (hx : x≤b) :
    up a b x * down a b x = norm a b := by
  unfold down up norm
  rw [Nat.sub_sub_self hx, Nat.mul_pow]
  calc
    _ = a^(b-x)*a^x*((a+1)^x*(a+1)^(b-x)) := by grind
    _ = _ := by rw [←Nat.pow_add,←Nat.pow_add,Nat.sub_add_cancel hx,Nat.add_sub_of_le hx]

theorem moments (a b : Nat) (hU : Product U) (hf : Lip f) (h : ∀ x, f x≤b) :
    (2*a^2)^d * (acc U (fun v => up a b (f v))*acc U (fun v => down a b (f v))) ≤
      (2*a^2+1)^d*norm a b*(mass U)^2 := by
  apply tensor hU
  · intro x i z
    exact move (h x) (h _) (hf x i z)
  · intro x i z
    have := hf x i z
    unfold down
    apply move (Nat.sub_le _ _) (Nat.sub_le _ _)
    unfold gap at *
    omega
  · exact fun x => Nat.le_of_eq (same a (h x))
end

/-! Two integer bounds for geometric growth. -/

section
/-- Bernoulli's inequality with an integer denominator. -/
theorem lower_pow (a t : Nat) : (a+t)*a^t ≤ a*(a+1)^t := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    have := Nat.mul_le_mul_right (a+1) ih
    have := Nat.zero_le (n*a^n)
    grind

theorem double_pow (a : Nat) (ha : 0<a) (k : Nat) :
    2^k*a^(a*k) ≤ (a+1)^(a*k) := by
  have ht : 2*a^a ≤ (a+1)^a := by
    apply Nat.le_of_mul_le_mul_left _ ha
    have := lower_pow a a
    grind
  simpa only [Nat.mul_pow,←Nat.pow_mul] using Nat.pow_le_pow_left ht k

theorem upper_pow (n t : Nat) : (n+1)*(n+1)^t ≤ (n+1)*n^t+t*(n+1)^t := by
  induction t with
  | zero => simp
  | succ j ih =>
    have hh := Nat.mul_le_mul_right n ih
    have := Nat.zero_le (j*(n+1)^j)
    rw [Nat.pow_succ (n+1), Nat.pow_succ n]
    grind

theorem block (a k : Nat) : (2*a^2+1)^(a^2*k) ≤ 2^k*(2*a^2)^(a^2*k) := by
  have ht : (2*a^2+1)^(a^2) ≤ 2*(2*a^2)^(a^2) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<a^2+1 by omega)
    have := upper_pow (2*a^2) (a^2)
    have := Nat.zero_le ((2*a^2)^(a^2))
    grind
  simpa only [Nat.mul_pow, ←Nat.pow_mul, Nat.mul_assoc] using Nat.pow_le_pow_left ht k

theorem spend (ha : 0<a) (hd : d≤a^2*k) :
    (2*a^2+1)^d ≤ 2^k*(2*a^2)^d := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hd
  have hm := block a k
  rw [ht,Nat.pow_add,Nat.pow_add] at hm
  apply Nat.le_of_mul_le_mul_right _
    (show 0<(2*a^2)^t from Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos ha)))
  rw [Nat.mul_assoc (2^k)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) t)) hm
end

end Ternary.Sanderling
