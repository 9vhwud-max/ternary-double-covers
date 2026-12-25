import Ternary.OspreyCap

/-! Every direction sees exactly two positive triple supports, independently of rank four. -/
namespace Ternary.Osprey
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding gap
open Myrtle hiding premium
open Hazel Ibis Harrier Petrel

variable {A : List (Box 6)} {B : List (Box 5)} {s r i j k l : Fin 6} {o : Fin 6 → Z}
variable {v w : Z}

open Dipper
open Wagtail hiding packet

theorem total31 (H : Peak A s o) : sumI (fun i => row2 A i+spoke A i)=186 := by
  have r : sumI (row2 A)=4*C A 2+6*C A 3 := all_axes A 2
  rw [sumI_add,spokes H,r,H.c,H.t]

theorem positive (H : Peak A s o) : 0<spoke A s := by
  apply Nat.lt_of_not_ge; intro z
  have g := Petrel.line_total A s
  rw [H.center,H.lines] at g
  have q (v : Z) : 11≤C (restrictList A s v) 2 := by
    have l : C (restrictList A s v) 1 ≤ lineSum A (fun B => C B 1) s :=
      sum3ge (fun t => C (restrictList A s t) 1) v
    exact ((paid (restrict_double H.double s v) (H.centre v)).1 (by omega)).1
  have r (i : Fin 6) : 31+(if i=s then 1 else 0)≤row2 A i+spoke A i := by
    by_cases e : i=s
    · subst i
      have := q 0; have := q 1; have := q 2
      simp only [row2,lineSum,sum3,ite_true]; omega
    rw [ite_eq_right e,Nat.add_zero]; exact blank_budget H e
  have h := sumI_mono r
  rw [sumI_add,p_one,sumI_delta,total31 H] at h; omega

theorem one_pair (H : Arms A s r o) (p : 0<Xij A i j) : spoke A i=Xij A i j := by
  have g := H.lines_sum p; have b := Petrel.line_total A i
  rw [H.lines] at b; omega

theorem balanced (H : Arms A s r o) (i : Fin 6) : row2 A i + spoke A i = 31 := by
  have h (u : Fin 6) : 31 ≤ row2 A u + spoke A u := by
    by_cases e : u=s
    · subst u
      have w := rounds H.toPeak s
      have t : Xij A s r=3 := (Xij_symm A s r).trans H.stem
      have := one_pair H (show 0<Xij A s r by omega)
      have := H.upper; omega
    exact blank_budget H.toPeak e
  apply (each_eq h _ i).symm
  rw [total31 H.toPeak,p_one]; decide

theorem balance (H : Arms A s r o) (i : Fin 6) : row2 A i=scale r s i := by
  have u := balanced H i
  have p := H.stem
  by_cases ir : i=r
  · subst i
    have := one_pair H (show 0<Xij A r s by omega)
    rw [scale,ite_eq_left rfl,ite_eq_right H.rs]; omega
  by_cases e : i=s
  · subst i
    have t : Xij A s r=3 := (Xij_symm A s r).trans H.stem
    have := one_pair H (show 0<Xij A s r by omega)
    rw [scale,ite_eq_left rfl,ite_eq_right ir]; omega
  obtain ⟨j,_,_,_,x,_⟩ := H.pair i ir e
  have := one_pair H (show 0<Xij A i j by omega)
  rw [scale,ite_eq_right ir,ite_eq_right e]; omega

theorem credit_sum (H : Peak A s o) : sumI (lineSum A gap)+71=4*C A 4 := by
  have g := Skylark.joint_weight H.double
  have e : sumCuts gap A+828=sumCuts Skylark.weight A := by
    have x : sumCuts (fun B => gap B+46) A=sumCuts Skylark.weight A := by
      unfold sumCuts; apply congrArg sumI; funext i
      apply congrArg sum3; funext v
      exact gap_eq (restrict_double H.double i v)
    rw [cut_add,const_sum] at x
    exact x
  rw [H.noPoints,H.lines,H.c,H.t] at g
  change sumCuts gap A+71=4*C A 4
  omega

end Ternary.Osprey
