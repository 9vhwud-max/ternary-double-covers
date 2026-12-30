import Ternary.GreenbrowFlat

/-! Thin boxes: at most one pair side. -/
namespace Ternary.Greenbrow
open Cycle Lift
set_option maxHeartbeats 6570000
set_option maxRecDepth 6576

open Rustywing Amberwing
variable {d : Nat} {b : Tile}

theorem at_most (r : rank b ≤ 1) (i : Hue) : pairs b i ≤ 1 := by
  unfold rank tri at r
  rcases hues i with rfl|rfl|rfl <;> omega

theorem per_face (r : rank b ≤ 1) (i : Hue) :
    product (edge i) b ≤ 1+pairs b i ∧
      (0 < ones b i → product (edge i) b = 0) := by
  rw [face]
  have t := at_most r i
  split
  · have m : pairs b i = 0 ∨ pairs b i = 1 := by omega
    rcases m with h|h <;> rw [h] <;> simp_all
  · omega

theorem thin_credit (r : rank b ≤ 1) (f : 2 < faces b) :
    faces b ≤ 4 ∧ 1 ≤ corners b := by
  obtain ⟨p,j⟩ := per_face r 0
  obtain ⟨q,k⟩ := per_face r 1
  obtain ⟨s,l⟩ := per_face r 2
  simp only [faces,tri] at f ⊢
  unfold rank tri at r
  have z : ∃ i, tri (ones b) = ones b i ∧ pairs b i = 0 := by
    unfold tri
    by_cases a : 0 < ones b 0
    · exact ⟨0,by omega⟩
    by_cases v : 0 < ones b 1
    · exact ⟨1,by omega⟩
    by_cases w : 0 < ones b 2
    · exact ⟨2,by omega⟩
    by_cases y : 0 < pairs b 0
    · exact ⟨1,by omega⟩
    exact ⟨0,by omega⟩
  obtain ⟨i,t,m⟩ := z
  exact ⟨by omega,from_census i t m⟩

theorem short (h : b.length < 2) : Canonical b := by
  cases b with
  | nil => exact ⟨0,by simp⟩
  | cons t b =>
    have : b=[] := List.eq_nil_of_length_eq_zero (by simp at h; omega)
    subst b
    exact ⟨tag t,by simp⟩

theorem thin_safe (r : rank b ≤ 1) : Safe b.length b := by
  by_cases e : b.length < 2
  · exact flat_safe (short e)
  unfold Safe
  by_cases w : 2 < faces b
  · obtain ⟨j,k⟩ := thin_credit r w
    have t : 4 ≤ 2^b.length := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt e)
    have u := Nat.mul_le_mul_left (2^b.length) k
    omega
  omega

def Simple (b : Tile) := Canonical b ∨ rank b ≤ 1

theorem simple_safe (v : Simple b) : Safe b.length b := by
  rcases v with q|q
  · exact flat_safe q
  · exact thin_safe q

end Ternary.Greenbrow
