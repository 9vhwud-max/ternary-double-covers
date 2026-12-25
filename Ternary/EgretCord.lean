import Ternary.EgretCredit

/-! Two slopes on the centre and the blank axes. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
theorem cord (h : Double A) (a : C A 0=0) (b : C A 1=3)
    (i : Fin 6) :
    1035+2*C A 2*Xi A i ≤ 35*sum3 (fun v => C (restrictList A i v) 1) +
      30*sum3 (fun v => C (restrictList A i v) 2)+153*Xi A i := by
  rcases support h a b i with z|z
  · have m (v) := Egret.relief (restrict_double h i v) (show C (restrictList A i v) 0=0 from
      by have := one_cut A i v; omega)
    have := m 0; have := m 1; have := m 2
    simp only [z,Nat.mul_zero,sum3]; omega
  have r := source_sum A i
  simp only [sum3,Harrier.src] at r
  have t (v) := (Petrel.five (restrict_double h i v)).1
  have := t 0; have := t 1; have := t 2
  have w := uncut A i
  simp only [sum3,z] at w ⊢
  omega

theorem heavy_pair (h : Double A) (a : C A 0=0) (b : C A 1=3) :
    2613≤127*C A 2+90*C A 3 := by
  have g := sumI_mono (cord h a b)
  simp only [Wagtail.p_one,sumI_add,sumI_mul,all_axes,sum_Xi,b,Nat.reduceAdd] at g
  omega

end Ternary.Egret
