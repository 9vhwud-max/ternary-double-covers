import Ternary.ZosteropsRefund

/-! Using the joint cap exactly where the degree estimate becomes insufficient. -/
namespace Ternary.Zosterops
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

open Skua

/-- Either few incidences, or enough heavy points and few quiet sections. -/
theorem dichotomy {u t f q : Nat} (ht : 0<t)
    (hg : f + 4*t ≤ 4*t*t)
    (hj : 4*t*q + f ≤ 8*u*t) :
    f + 4*u ≤ 4*u*t ∨ (u+1 ≤ t ∧ q ≤ u) := by
  by_cases e : f + 4*u ≤ 4*u*t
  · exact .inl e
  have hx : u+1 ≤ t := by
    by_cases he : t ≤ u
    · have hh := Nat.mul_le_mul_right (t-1) he
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one] at hh
      have a := Nat.mul_le_mul_left u ht
      have b := Nat.mul_le_mul_left t ht
      rw [Nat.mul_one] at a b
      rw [Nat.mul_assoc] at hg e
      omega
    omega
  refine .inr ⟨hx,?_⟩
  by_cases hh : q ≤ u
  · exact hh
  have hb := Nat.mul_le_mul_left (4*t) (show u+1 ≤ q by omega)
  grind

theorem purchase {n t f q : Nat} (ht : 0<t) (hq : q ≤ 2*(n+1))
    (hf : f ≤ 4*(n+1)*t) (hg : f + 4*t ≤ 4*t*t)
    (hj : 4*t*q + f ≤ 8*(n+1)*t) :
    rebate n*f + extra n*q ≤ 2*(n+1)*extra n*t := by
  rcases dichotomy ht hg hj with e|⟨he,hb⟩
  · have a := Nat.mul_le_mul_left (rebate n) e
    have b := Nat.mul_le_mul_left (extra n) hq
    have c := Nat.mul_le_mul_left ((n+1)*(t-1)) (prices n).1
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
    rw [hk,Nat.add_sub_cancel_left] at c
    subst t
    grind
  have a := Nat.mul_le_mul_left (rebate n) hf
  have b := Nat.mul_le_mul_left (extra n) hb
  have c := Nat.mul_le_mul_left (n+1) (growing n t he)
  grind

theorem cost (h : Double L) (hj : J.Nodup) {n : Nat} (he : J.length=n+1)
    (ht : 0<room J (storm L) c) :
    rebate n*room J (spent L J) c + extra n*total J (tickets L J c) ≤
      2*J.length*extra n*room J (storm L) c := by
  have a := tickets_cap hj ht
  have b := spent_cap L J c
  have g := degree_cap h hj c
  have p := joint_cap h hj c
  rw [he] at a b p ⊢
  exact purchase ht a b g p

end Ternary.Zosterops
