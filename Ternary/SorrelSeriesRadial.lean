import Ternary.SorrelSeriesTest

/-! Weighted distance on a list of coordinates. -/
namespace Ternary.SorrelSeries
open Cycle Lift
set_option maxHeartbeats 13770000
set_option maxRecDepth 13776

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
abbrev Letter := Fin 3
abbrev Code (ι α : Type) := ι → α → Letter

def kernel (I : List α) (x y : α → Letter) (q : Rat) :=
  prodQ I (fun i => if x i=y i then 1 else q)

theorem eq (I : List α) (x : α → Letter) (q : Rat) :
    kernel I x x q=1 := by
  simp only [kernel,ite_true,SorrelProduct.eqConst,oneP]

theorem commute (I : List α) (x y : α → Letter) (q : Rat) :
    kernel I x y q=kernel I y x q := by
  unfold kernel
  exact SorrelProduct.same (fun i _ => by simp only [eq_comm])

theorem times (I : List α) (x y : α → Letter) (a b : Rat) :
    kernel I x y (a*b)=kernel I x y a*kernel I x y b := by
  unfold kernel
  rw [←SorrelProduct.pair]
  exact SorrelProduct.same (fun i _ => by split <;> simp)

theorem power (I : List α) (x y : α → Letter) (a : Rat) (n : Nat) :
    kernel I x y (a^n)=(kernel I x y a)^n := by
  unfold kernel
  rw [←SorrelProduct.power]
  exact SorrelProduct.same (fun i _ => by split <;> simp [oneP])

theorem nonneg (I : List α) (x y : α → Letter) (p : 0≤a) :
    0≤kernel I x y a := by
  unfold kernel
  induction I with
  | nil => rw [SorrelProduct.nil]; decide
  | cons i I ih =>
    rw [SorrelProduct.cons]
    exact Rat.mul_nonneg (by split; decide; exact p) ih

theorem mono (I : List α) (x y : α → Letter) (p : 0≤a) (h : a≤b) :
    kernel I x y a≤kernel I x y b := by
  induction I with
  | nil => exact Rat.le_refl
  | cons i I ih =>
    change (if x i=y i then 1 else a)*kernel I x y a ≤
      (if x i=y i then 1 else b)*kernel I x y b
    exact mulLe (by split; exact Rat.le_refl; exact h) ih (nonneg I x y p)
      (by split; decide; exact Rat.le_trans p h)

end Ternary.SorrelSeries
