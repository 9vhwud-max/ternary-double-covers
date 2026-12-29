import Ternary.FlyeaterMany

/-! Comparing the joint deletion budget at earlier stages. -/
namespace Ternary.Thrush
open Lower Chart
set_option maxHeartbeats 3560000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
open Weka
variable {i : Fin d} {x : Window d}
open Browncreeper
variable {D Q : List (Box d)} {J K : List (Fin d)} {q r : Nat}
variable {W : List (Window d)} {Y : List (Window (d+1))}
open Hornedowl
variable {b c e k : Nat}
open Mistletoebird
variable {R : Nat → Nat → Prop} {Z : List (Window d)}
open Flyeater
variable {q₀ w₀ w s m a : Nat}
/-- Price of a batch at k remaining cuts, and the total including
the union of k possible batches of the same maximum price. -/
def price (k c q w : Nat) := 2^k*2*q+c*w

def bill (k c q₀ w₀ q w : Nat) := price k c q₀ w₀ + k*price k c q w

theorem up (h : 1≤s) (l : 1≤c) :
    price (k+s) 2 q w≤2^s*price k c q w := by
  have u : 2≤2^s*c := by
    have v := Nat.pow_le_pow_right (n:=2) (by decide) h
    have z := Nat.mul_le_mul_left (2^s) l
    omega
  unfold price
  rw [Nat.mul_add (2^s),Nat.pow_add]
  apply Nat.add_le_add
  · exact Nat.le_of_eq (by ac_rfl)
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ u

theorem earlier (h : 1≤s) (l : 1≤c) (n : 3≤k) :
    3*bill (k+s) 2 q₀ w₀ q w≤(3+s)*2^s*bill k c q₀ w₀ q w := by
  have y : 3*(k+s)≤(3+s)*k := by
    rw [Nat.mul_add,Nat.add_mul]
    have := Nat.mul_le_mul_left s n
    omega
  unfold bill
  rw [Nat.mul_add 3,Nat.mul_add ((3+s)*2^s)]
  apply Nat.add_le_add
  · apply Nat.le_trans (Nat.mul_le_mul_left 3 (up h l))
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  rw [←Nat.mul_assoc 3]
  apply Nat.le_trans (Nat.mul_le_mul y (up h l))
  exact Nat.le_of_eq (by ac_rfl)

theorem margin (r s : Nat) (h : r+s=7) (a : 1≤s) :
    (3+s)*2^s*12 ≤ 3*(Goosander.value r-2^r)*4^s := by
  have v : ∀ j : Fin 7, (3+(7-j.val))*2^(7-j.val)*12 ≤
      3*(Goosander.value j.val-2^j.val)*4^(7-j.val) := by decide +kernel
  rw [show s=7-r by omega]
  exact v ⟨r,by omega⟩

end Ternary.Thrush
