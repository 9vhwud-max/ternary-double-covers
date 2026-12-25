import Ternary.MartinNine

/-! With at least three unit edges use the global bound on the pair mass. -/
namespace Ternary.Martin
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

variable {A : List (Box 9)} {x y : Fin 9} {z : Fin 9 → Z} {π : Fin 9 → Fin 9}
theorem guard {U B : Nat} (a : 3≤U) (b : U+B≤8) : 16+2*(U*B)≤7*U+5*B := by
  by_cases x : 6≤U
  · have y := Nat.mul_le_mul_left U (show B≤2 by omega)
    omega
  have z : U=3 ∨ U=4 ∨ U=5 := by omega
  rcases z with q|q|q <;> rw [q] <;> omega

theorem sparse (H : Hub A x z) (F : Routing A x π) (v : degree A unit x≤2) :
    sumI (request A x)≤sumI (return9 A x)+4 := by
  have t (y) :
      request A x y+two (Xij A x y)+2*degree A unit x*base x y ≤
      return9 A x y+2*unit (Xij A x y)+(4+degree A two x)*base x y := by
    by_cases e : y=x
    · subst y
      have := (reduce_centre A x).1 v
      simp only [show Xij A x x=0 by simp [Xij],show two 0=0 by decide,show unit 0=0 by decide,
        base,ite_true,Nat.mul_one]; omega
    simpa only [base,ite_eq_right e,Nat.mul_zero,Nat.add_zero] using (leaf H F e).1
  have u := sumI_mono t
  simp only [sumI_add,sumI_mul,base_sum,Nat.mul_one] at u
  unfold degree at u
  omega

theorem abundant (H : Hub A x z) (F : Routing A x π) (v : 3≤degree A unit x)
    (c : C A 2≤33) : sumI (request A x)≤sumI (return9 A x)+4 := by
  have t (y) : request A x y+4*unit (Xij A x y)+2*two (Xij A x y)+1+
      (2*degree A unit x+3*degree A two x)*base x y ≤
      return9 A x y+degree A heavy y+degree A two y+
        (2*(degree A unit x*degree A two x)+1)*base x y := by
    by_cases e : y=x
    · subst y
      have := (reduce_centre A x).2 v
      simp only [show Xij A x x=0 by simp [Xij],show two 0=0 by decide,show unit 0=0 by decide,
        base,ite_true,Nat.mul_one]; omega
    simpa only [base,ite_eq_right e,Nat.mul_zero,Nat.add_zero] using (leaf H F e).2
  have u := sumI_mono t
  simp only [sumI_add,sumI_mul,p_one,base_sum,Nat.mul_one] at u
  change sumI (request A x)+4*degree A unit x+2*degree A two x+1*9+
      (2*degree A unit x+3*degree A two x)≤
      sumI (return9 A x)+mass A heavy+mass A two+(2*(degree A unit x*degree A two x)+1) at u
  have := total_degree A x
  have p := guard (B:=degree A two x) v (by omega)
  have := vote_mass H F
  have := (mass_floor A).1
  have := unit_mass H
  omega

end Ternary.Martin
