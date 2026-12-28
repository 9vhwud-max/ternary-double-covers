import Ternary.TrogonSides

/-! No four light star faces under parity and a three-neighbour zero rule. -/
namespace Ternary.Trogon
open Lower Chart
set_option maxHeartbeats 2850000
set_option maxRecDepth 4096

open Poliolimnas Baldibis Greylag
variable {p : Field}

theorem center (h : High p) :
    0<tri (fun i => p (some i) none none none)+
      tri (fun i => p none (some i) none none)+
      tri (fun i => p none none (some i) none)+
      tri (fun i => p none none none (some i))+p none none none none := by
  simp only [tri]
  by_cases z : p none none none none=0
  · rcases h none none none none (.inl rfl) z with v|v|v|v <;>
      have := v.2 0 <;> dsimp only at this <;> omega
  omega

theorem exceeds (h : High p) (a : OddFree (sideA p)) (b : OddFree (sideB p))
    (c : OddFree (sideC p)) (d : OddFree (sideD p)) :
    40<cost (sideA p) ∨ 40<cost (sideB p) ∨
      40<cost (sideC p) ∨ 40<cost (sideD p) := by
  by_cases ma : cost (sideA p)≤40
  case neg => exact .inl (Nat.lt_of_not_ge ma)
  by_cases mb : cost (sideB p)≤40
  case neg => exact .inr (.inl (Nat.lt_of_not_ge mb))
  by_cases mc : cost (sideC p)≤40
  case neg => exact .inr (.inr (.inl (Nat.lt_of_not_ge mc)))
  by_cases md : cost (sideD p)≤40
  case neg => exact .inr (.inr (.inr (Nat.lt_of_not_ge md)))
  exfalso
  refine forbidden (p none none none none) (prism (q:=sideA p) a ma) (prism (q:=sideB p) b mb)
    (prism (q:=sideC p) c mc) (prism (q:=sideD p) d md) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (center h)
    (Nat.le_trans (Nat.le_of_eq (expand (sideA p))) ma) (Nat.le_trans (Nat.le_of_eq (expand (sideB p))) mb)
    (Nat.le_trans (Nat.le_of_eq (expand (sideC p))) mc) (Nat.le_trans (Nat.le_of_eq (expand (sideD p))) md)
  · intro i j e
    have z := h none none (some i) (some j) (by simp) e
    simp [Rise] at z
    exact z.symm
  · intro i j e
    have z := h none (some i) none (some j) (by simp) e
    simp [Rise] at z
    exact z.symm
  · intro i j e
    have z := h none (some i) (some j) none (by simp) e
    simp [Rise] at z
    exact z.symm
  · intro i j e
    have z := h (some i) none none (some j) (by simp) e
    simp [Rise] at z
    exact z.symm
  · intro i j e
    have z := h (some i) none (some j) none (by simp) e
    simp [Rise] at z
    exact z.symm
  · intro i j e
    have z := h (some i) (some j) none none (by simp) e
    simp [Rise] at z
    exact z.symm
  · intro i e
    have z := h (some i) none none none (by simp) e
    simp [Rise] at z
    exact z
  · intro i e
    have z := h none (some i) none none (by simp) e
    simp [Rise] at z
    exact z
  · intro i e
    have z := h none none (some i) none (by simp) e
    simp [Rise] at z
    exact z
  · intro i e
    have z := h none none none (some i) (by simp) e
    simp [Rise] at z
    exact z

end Ternary.Trogon
