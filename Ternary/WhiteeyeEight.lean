import Ternary.WhiteeyeDisjoint

/-! Explicit witnesses for eight columns with a linear deduction for each further box. -/
namespace Ternary.Whiteeye
open Lower Chart
set_option maxHeartbeats 3570000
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
open Thrush
variable {n t : Nat}
def Region (k c g q w : Nat) := Thrush.bill k c 0 0 q w < g

def mass1 (k : Nat) := 4*4^k+16*3^k

def mass2 (k : Nat) := 5*4^k+15*3^k

def quota (k q : Nat) := (mass1 k-1)/k+1-2^k*2*q

theorem reach (u : w<quota k q) : Region k 1 (mass1 k) q w := by
  have h : 2^k*2*q+w≤(mass1 k-1)/k := by unfold quota at u;omega
  have t := Nat.le_trans (Nat.mul_le_mul_left k h) (Nat.mul_div_le _ _)
  have z : 0<mass1 k := Nat.add_pos_left (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) _
  simp only [Region,Thrush.bill,Thrush.price,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.one_mul]
  omega

theorem dense8 (y : d=7+k) (n : 3≤k) (p : Double A) (t : A.length≤2^d) :
    ∃ J : List (Fin d), J.Nodup ∧ J.length=8 ∧ Stair A [] [] (Region k 1 (mass1 k)) J := by
  have z : 0<mass1 k := Nat.add_pos_left (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) _
  have a : Region k 1 (mass1 k) 0 0 := by simpa [Region,Thrush.bill,Thrush.price] using z
  exact Flyeater.select a p (Thrush.dense y n t (fun _ _ h => h))

theorem strong8 (y : d=7+k) (n : 3≤k) (p : Double A) (t : A.length≤2^d) :
    ∃ J : List (Fin d), J.Nodup ∧ J.length=8 ∧ Stair A [] [] (Region k 2 (mass2 k)) J := by
  have z : 0<mass2 k := Nat.add_pos_left (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) _
  have a : Region k 2 (mass2 k) 0 0 := by simpa [Region,Thrush.bill,Thrush.price] using z
  exact Flyeater.select a p (Thrush.strong y n t (fun _ _ h => h))

end Ternary.Whiteeye
