import Ternary.WagtailWedge

/-! Every blank chooses a neighbour. Its three forward parities leave two units on every blank gap. -/
namespace Ternary.Wagtail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

structure Aim (L : List (Box d)) (s i j : Fin d) : Prop where
  blank : i ≠ s
  ne : i ≠ j
  heavy : 3 ≤ Xij L i j
  odd : arrow L i j
  signal : 2+base s j ≤ sum3 (fun v => Y L i j v % 2)

theorem choose_aim (H : Hub L s o) (i : Fin d) (a : i ≠ s) : ∃ j, Aim L s i j := by
  have e := H.rest i a
  by_cases q : ∃ j, j ≠ s ∧ arrow L i j
  · obtain ⟨j,b,z⟩ := q
    have ij : i ≠ j := by
      intro t; subst j
      obtain ⟨v,p⟩ := z; simp [Y,total_const] at p
    refine ⟨j,a,ij,arrow_cost H.double H.noPoints ij e (H.rest j b) z,z,?_⟩
    have h := Y_sum L i j ij
    rw [H.rest j b] at h
    obtain ⟨v,p⟩ := z
    simp only [base,b,ite_false,sum3] at h ⊢
    rcases three v with rfl|rfl|rfl <;> omega
  have full (v : Z) : Y L i s v % 2 = 1 := by
    have r := odd_row H.double H.noPoints i e v
    rw [sum_residue] at r
    have p : (fun j => Y L i j v % 2) = fun j => Y L i s v % 2 * (if j=s then 1 else 0) := by
      funext j; by_cases b : j=s
      · simp [b]
      have t : Y L i j v % 2 ≠ 1 := fun u => q ⟨j,b,v,u⟩
      rw [ite_eq_right b,Nat.mul_zero]; omega
    rw [p,sumI_mul,sumI_delta] at r
    omega
  refine ⟨s,a,a,?_,⟨0,full _⟩,?_⟩
  · have p (v) : 3 ≤ Y L i s v := by
      have := full v
      have := Y_ne_one H.double H.noPoints i e s v
      omega
    have t := Y_sum L i s a
    rw [H.center,sum3] at t
    have := p 0; have := p 1; have := p 2; omega
  · simp [base,sum3,full]

theorem Aim.mutual (p : Aim L s i j) (q : Aim L s j i) (H : Hub L s o) :
    4 ≤ Xij L i j :=
  both_cost H.double H.noPoints p.ne (H.rest i p.blank) (H.rest j q.blank) p.odd q.odd

theorem Aim.visible (p : Aim L s i j) (D : Distinct i j k) (a : k ≠ s) (o : Fin d → Z) :
    2+base s j ≤ cells L s o i j k := by
  rw [both_blank p.blank a]
  have t := p.signal
  have q (v : Z) : Y L i j v % 2 ≤ sum3 (fun w => row L i k j v w % 2) := by
    rw [← row_marginal L D]; simp only [sum3]; omega
  have a := q 0; have b := q 1; have c := q 2
  simp only [sum3] at t a b c ⊢; omega

end Ternary.Wagtail
