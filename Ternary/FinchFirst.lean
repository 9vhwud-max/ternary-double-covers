import Ternary.FinchFive

/-! A reciprocal edge below three per blank; the centre cannot have degree one. -/
namespace Ternary.Finch
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis hiding degree
variable {f : Fin d → Fin d}

open Wagtail


open Magpie

theorem reciprocal (H : Hub L s o) (short : C L 2 < 3*(d-1)) :
    ∃ j k, j≠s ∧ k≠s ∧ j≠k ∧ 4≤Xij L j k := by
  obtain ⟨f,F⟩ := routing H
  apply Classical.byContradiction; intro h
  have u (j k) : 3*votes s f j k ≤ Xij L j k := by
    have p := vote_price H F j k
    by_cases t : votes s f j k=2
    · have := pick_one s f j k; have := pick_one s f k j
      unfold votes at t
      have a := F.aim (i:=j) (j:=k) (by omega)
      have b := F.aim (i:=k) (j:=j) (by omega)
      exact (h ⟨j,k,a.blank,b.blank,a.ne,a.mutual b H⟩).elim
    omega
  have q : 3*plane (votes s f)≤2*C L 2 := by
    rw [← plane_mul,← sum_Xij]
    exact sumI_mono (fun j => sumI_mono (u j))
  rw [vote_total] at q; omega

theorem not_one (H : Hub L s o) : Zinc.deg L s≠1 := by
  cases d with
  | zero => exact Fin.elim0 s
  | succ n =>
    intro e
    have small (v) : C (restrictList L s v) 1 ≤ 1 := by
      have t (j) : Y L s j v ≤ Xij L s j := by
        by_cases u : s=j
        · subst j; rw [Wren.diag]; exact Nat.zero_le _
        have := Y_cap L s j u v; rw [H.rest j (Ne.symm u)] at this; omega
      have r := sumI_mono t
      rw [sumY] at r
      exact Nat.le_trans r (Nat.le_of_eq e)
    have z := Wren.six_points H.double s (by rw [H.noPoints,H.center]) small
    have t := Zinc.width1 L s
    simp only [sum3,z,H.center,H.lines,e] at t; omega

end Ternary.Finch
