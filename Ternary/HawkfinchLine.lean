import Ternary.HawkfinchLast

/-! At threshold one in an even list, a last gap is an entirely empty line. -/
namespace Ternary.Hawkfinch
open Lower Chart
set_option maxHeartbeats 3460000
set_option maxRecDepth 4096

open Greylag Cisticola
variable {a d : Nat} {A : List (Box d)} {L : List (Box (d+1))}
variable {i : Fin (d+1)}
theorem children {next : Cut → Schedule d}
    (h : visits a (.step i next) L=0) (u : Cut) :
    visits a (next u) (takeCut L i u)=0 := by
  rw [visits] at h
  unfold Antpitta.tally at h
  split at h
  · contradiction
  simp only [Greylag.four] at h
  rcases Rosella.choices u with rfl|rfl|rfl|rfl <;> omega

theorem no_small (e : FlareCut.Balanced A) {T : Schedule d}
    (t : visits 1 T A=0) (p : 0<d) : 2^d≤A.length := by
  induction T with
  | done => omega
  | @step r j next ih =>
    by_cases b : r=0
    · have w : gap A≤1 := Nat.le_of_not_lt (fun u =>
        by have := Antpitta.active (square (a:=1) (by decide) (.step j next) A) u;omega)
      subst r
      have := Mint.noUnit e
      simp only [gap] at w ⊢
      omega
    have h (u : Cut) := ih u (take_even e j u) (children t u) (by omega)
    have := h (some 0)
    have := h (some 1)
    have := h (some 2)
    have := h none
    have y := balance A j
    rw [Greylag.four] at y
    rw [Nat.pow_succ]
    omega

theorem empty_line {next : Cut → Schedule d}
    (e : FlareCut.Balanced L) (b : 1<gap L)
    (h : Greylag.four (fun u => visits 1 (next u) (takeCut L i u))=0) :
    d=0 ∧ L=[] := by
  have t := (last (by decide : 0<1) h).2 rfl b
  by_cases w : d=0
  · refine ⟨w,List.eq_nil_of_length_eq_zero ?_⟩
    simp only [gap,w] at b
    omega
  have z : visits 1 (next none) (takeCut L i none)=0 := by
    simp only [Greylag.four] at h;omega
  have := no_small (take_even e i none) z (by omega)
  have v := t.2 none
  unfold gap at v
  omega

end Ternary.Hawkfinch
