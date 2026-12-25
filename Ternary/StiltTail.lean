import Ternary.StiltNine

/-! Two rank-two occurrences and nine lines force at least nineteen triples. -/
namespace Ternary.Stilt
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Egret
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
theorem not_penultimate (h : Double A) (a : C A 0=0) (i : Fin 6) :
    Xi A i≤C A 1 ∧ Xi A i+1≠C A 1 := by
  have t := sumI_ge (Xi A) i
  rw [sum_Xi] at t
  refine ⟨t,fun q => ?_⟩
  have r : Xi A=fun j => if j=i then Xi A i else 0 := by
    funext j
    by_cases e : j=i
    · simp [e]
    rw [ite_eq_right e]
    have p := sum_two_le (Xi A) e
    rw [sum_Xi] at p
    have := Xi_no_one h a j; omega
  have u := sum_Xi A
  rw [r,single] at u; omega

theorem few_pairs {j p K : Nat} {x y z : Z → Nat}
    (f : Sheet 9 2 j p K x y z) (a : j≤9) (t : j+1≠9) :
    198+p≤18*K+22*j := by
  have := f.room
  by_cases s : j=0
  · subst j; have := f.zero; omega
  by_cases e : j≤5
  · have := f.low e; omega
  by_cases w : j=9
  · omega
  by_cases l : K≥4
  · omega
  have := f.broad (by omega) (by omega) (by omega)
  omega

theorem nine_pairs (h : Double A) (a : C A 0=0)
    (b : C A 1=9) (c : C A 2=2) : 19≤C A 3 := by
  have g (i : Fin 6) : 198+spoke A i≤18*dues A i+22*Xi A i := by
    have f := sheet h a i
    have := not_penultimate h a i
    rw [b,c] at f; exact few_pairs f (by omega) (by omega)
  have u := sumI_mono g
  have r : sumI (spoke A)=2*C A 2 := sum_Xij A
  rw [sumI_add,Wagtail.p_one,r,sumI_add,sumI_mul,sumI_mul,sum_dues,sum_Xi] at u
  have := mod32 h; omega

end Ternary.Stilt
