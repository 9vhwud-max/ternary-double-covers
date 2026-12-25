import Ternary.EgretGrouped

/-! Count every old pair through both ranks of one axis. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
theorem uncut (A : List (Box 6)) (i : Fin 6) :
    2*C A 2 ≤ sum3 (fun v => C (restrictList A i v) 1)+
      2*sum3 (fun v => C (restrictList A i v) 2) := by
  rw [per_axis,per_axis]
  unfold C
  rw [← total_scale,← total_scale,← total_plus]
  apply total_le
  intro x _
  rw [pairs_shrink x i]
  cases axis x i <;> simp [isPair] <;> split <;> simp_all <;> omega

theorem relief (h : Double B) (a : C B 0=0) :
    69≤7*C B 1+6*C B 2 := by
  have p := (Petrel.free h a).1
  unfold Petrel.price at p
  have z := Hazel.mod32 h
  have y := low_mod h
  by_cases x : C B 1=7
  · have := (Petrel.free h a).2.2.1 x; omega
  by_cases v : C B 1=5
  · have : 6≤C B 2 := by omega
    have : C B 2≠6 := by omega
    omega
  by_cases w : C B 1=9
  · have : C B 2≠0 := by omega
    omega
  omega

theorem support (h : Double A) (a : C A 0=0) (b : C A 1=3) (i : Fin 6) :
    Xi A i=0 ∨ Xi A i=3 := by
  have g := (sum_Xi A).trans b
  obtain ⟨s,c⟩ := find_odd (Xi A) (show sumI (Xi A)%2=1 by omega)
  have := sumI_ge (Xi A) s
  have := Xi_no_one h a s
  by_cases e : i=s
  · subst i; omega
  have := sum_two_le (Xi A) e
  omega

end Ternary.Egret
