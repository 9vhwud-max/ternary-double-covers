import Ternary.ClapperrailCore

/-! A single comparison transfers both row prices to shorter cuts. -/
namespace Ternary.Scarletwing
open Lower Chart
set_option maxHeartbeats 3700000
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
open Mistletoebird Meadowlark
open Rosyfinch
variable {m w s : Nat}
open Bristlebird
variable {E H : Fin d → Fin d → Prop}
open Cardinal
variable {n a t v : Nat} {P L₁ : Window d → Prop} {F : Fin d → Window d → Prop}
open Gumleaf
variable {S T : Window d → Prop} {R : Window (d+1) → Prop}
open Longspur
open Bluefinch
open Whistler
variable {U₀ : Nat → Nat → Prop}
open Clapperrail
/-- One cut price for the whole set of common deletion mixtures. -/
def Total (k r c q w : Nat) := k*(r*Cost k c q w)

def Gain (r k : Nat) := (Treepipit.value r-2^r)*4^k+Treepipit.extra r*3^k

theorem increase (h : 1≤s) (l : 1≤c) :
    Cost (k+s) 2 q w≤2^s*Cost k c q w := by
  have u : 2≤2^s*c := by
    have v := Nat.pow_le_pow_right (n:=2) (by decide) h
    have z := Nat.mul_le_mul_left (2^s) l
    omega
  unfold Cost
  rw [Nat.mul_add (2^s),Nat.pow_add]
  apply Nat.add_le_add
  · exact Nat.le_of_eq (by ac_rfl)
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ u

theorem grow (h : 1≤s) (l : 1≤c) (n : 3≤k) :
    21*Total (k+s) r 2 q w≤r*(3+s)*2^s*Total k 7 c q w := by
  have y : 3*(k+s)≤(3+s)*k := by
    rw [Nat.mul_add,Nat.add_mul]
    have := Nat.mul_le_mul_left s n
    omega
  have a := Nat.mul_le_mul y (increase (k:=k) (q:=q) (w:=w) h l)
  have z := Nat.mul_le_mul_left (r*7) a
  unfold Total
  apply Nat.le_trans _ (Nat.le_trans z _)
  · rw [show 21=7*3 by decide];exact Nat.le_of_eq (by ac_rfl)
  exact Nat.le_of_eq (by ac_rfl)

theorem margin (h : r+s=7) (a : 2≤r) (v : 1≤s) (n : 3≤k) :
    r*(3+s)*2^s*(4^k+19*3^k)≤21*Gain r (k+s) := by
  have := Thrush.discount n
  unfold Gain
  rw [Nat.pow_add 4 k s,Nat.pow_add 3 k s]
  rw [show s=7-r by omega]
  rcases (show r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    simp [Treepipit.value,Treepipit.extra] <;> omega

end Ternary.Scarletwing
