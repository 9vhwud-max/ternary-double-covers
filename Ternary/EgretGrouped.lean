import Ternary.EgretBands

/-! Across an axis the exception cannot be repeated cheaply. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
theorem grouped (h : Double A) (a : C A 0=2 ∨ C A 0=4 ∧ C A 1≤3) (i : Fin 6) :
    120 ≤ lineSum A band i+2*Xi A i := by
  have e := source_sum A i
  simp only [sum3,Harrier.src] at e
  have l := sumI_ge (Xi A) i
  rw [sum_Xi] at l
  exact combine (a:=C A 0) (by omega) e (one_cut A i 0) (one_cut A i 1) (one_cut A i 2)
    (band_bound (restrict_double h i 0)) (band_bound (restrict_double h i 1))
    (band_bound (restrict_double h i 2))

theorem middle (h : Double A) (a : C A 0=2 ∨ C A 0=4 ∧ C A 1≤3) :
    720≤36*C A 0+39*C A 1+32*C A 2+18*C A 3 := by
  have u := sumI_mono (grouped h a)
  rw [Wagtail.p_one,sumI_add,sumI_mul,sum_Xi] at u
  have e : sumI (lineSum A band) = sumCuts band A := rfl
  rw [e] at u
  unfold band at u
  rw [cut_add,cut_add,cut_mul,cut_mul,cut_mul] at u
  have z : sumCuts (fun B => C B 0) A=6*C A 0+2*C A 1 := all_axes A 0
  have q : sumCuts (fun B => C B 1) A=5*C A 1+4*C A 2 := all_axes A 1
  have r : sumCuts (fun B => C B 2) A=4*C A 2+6*C A 3 := all_axes A 2
  omega

end Ternary.Egret
