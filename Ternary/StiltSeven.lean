import Ternary.StiltSeats

/-! Seven lines and seven pairs force at least fifteen triples. -/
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
theorem seven_pairs (h : Double A) (a : C A 0=0)
    (b : C A 1=7) (c : C A 2=7) : 15≤C A 3 := by
  have g (i) : 10≤Xi A i+dues A i ∧
      (Xi A i+dues A i=10 → spoke A i+Xi A i=1+9*loud A i) := by
    have f := sheet h a i
    have := not_penultimate h a i
    rw [b,c] at f
    exact f.seven (by omega) (by omega) (Xi_no_one h a i)
  by_cases s : 15≤C A 3
  · exact s
  have t := mod32 h
  have e : sumI (fun i => Xi A i+dues A i) ≤ sumI (fun _ : Fin 6 => 10) := by
    rw [sumI_add,sum_Xi,sum_dues,Wagtail.p_one]; omega
  have q (i) := (g i).2 (each_eq (fun i => (g i).1) e i).symm
  have w := congrArg sumI (funext q)
  have r : sumI (spoke A)=2*C A 2 := sum_Xij A
  rw [sumI_add,r,sum_Xi,sumI_add,sumI_mul,Wagtail.p_one] at w
  omega

end Ternary.Stilt
