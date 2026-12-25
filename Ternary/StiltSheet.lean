import Ternary.StiltMarginal
import Ternary.EgretPrice

/-! Aggregate incidence, one-axis constraints and five-dimensional letter prices. -/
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
def dues (A : List (Box 6)) (i : Fin 6) := spoke A i + inc A i 3
abbrev dots (A : List (Box 6)) (i : Fin 6) (v : Z) := C (restrictList A i v) 0

theorem sum_dues (A : List (Box 6)) :
    sumI (dues A) = 2*C A 2 + 3*C A 3 := by
  unfold dues
  rw [sumI_add,inc_sum]; exact congrArg (· + 3*C A 3) (sum_Xij A)

theorem spoke_le (A : List (Box 6)) (i : Fin 6) : spoke A i ≤ C A 2 := by
  rw [← inc_two]; exact inc_le _ _ _

structure Tile (x y z : Nat) : Prop where
  par : (x+2*y+4*z)%8=6
  zero : x=0 → 3≤y ∧ (y=3 → 8≤z) ∧ (5≤y → 29≤3*y+2*z)
  two : x=2 → (y=6 ∧ z=0) ∨ 22≤3*y+2*z
  four : x=4 → (y=1 → 8≤z)

theorem tile (h : Double B) : Tile (C B 0) (C B 1) (C B 2) := by
  have m : (C B 0+2*C B 1+4*C B 2)%8=6 := by have := mod32 h; omega
  refine ⟨m,fun a => ?_, fun a => ?_, fun a b => by have := Avocet.four_one h a b; omega⟩
  · have r := free h a
    unfold Petrel.price at r
    have := base_price h
    omega
  · have r := paid h a
    have t := Avocet.two_four (by decide) h a
    by_cases e : C B 1=0
    · have := r.1 e; omega
    by_cases f : C B 1=2
    · have := r.2 f; omega
    by_cases g : C B 1=4
    · have := t g; omega
    omega

structure Sheet (b c j p K : Nat) (x y z : Z → Nat) : Prop where
  room : p≤c ∧ p≤K
  xs : x 0+x 1+x 2=2*j
  ys : y 0+y 1+y 2+j=b+2*p
  zs : z 0+z 1+z 2+3*p=c+2*K
  cap : ∀ v, x v≤j ∧ y v+j≤b+p ∧ z v+2*p≤c+K
  get : ∀ v, Tile (x v) (y v) (z v)

theorem sheet (h : Double A) (a : C A 0=0) (i : Fin 6) :
    Sheet (C A 1) (C A 2) (Xi A i) (spoke A i) (dues A i)
      (dots A i) (col A i) (rows A i) := by
  refine ⟨⟨spoke_le A i,Nat.le_add_right _ _⟩,?_,columns _ _,?_,?_,fun v => by
    unfold col Myrtle.first; rw [sumY]; exact tile (restrict_double h i v)⟩
  · have u := source_sum A i
    simpa only [sum3,Harrier.src,dots,a,Nat.zero_add] using u
  · have u := slice_balance A i 2
    rw [inc_two,show 2+1=3 from rfl] at u
    unfold rows dues; simp only [sum3] at u; omega
  intro v
  have u := one_cut A i v
  have s := slice_cap A i 1 v
  rw [show inc A i 1 = Xi A i from rfl,show 1+1=2 from rfl,inc_two] at s
  have r := slice_cap A i 2 v
  rw [inc_two,show 2+1=3 from rfl] at r
  unfold dots col Myrtle.first rows dues
  rw [sumY]; omega

end Ternary.Stilt
