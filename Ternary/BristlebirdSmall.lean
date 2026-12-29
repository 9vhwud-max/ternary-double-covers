import Ternary.BristlebirdPrice

/-! Strict pressure margins on sets of at most seven axes. -/
namespace Ternary.Bristlebird
open Lower Chart
set_option maxHeartbeats 3630000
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
theorem one_axis (v : 1≤d) (t : m≤2^d)
    (g : 2^d*q+2*w<3^(d-1)) : Room d 1 m q w := by
  have u := Nat.mul_le_mul_left (2^(d-1)) t
  have y : 2^(d-1)*2^d=2^1*4^(d-1) := by
    simpa only [show 1+(d-1)=d by omega] using Thrush.binary 1 (d-1)
  have c : 2^(d-1)*2=2^d := by rw [←Nat.pow_succ,show (d-1).succ=d by omega]
  left
  change 2^(d-1)*(m+2*q)+2*w < 2*4^(d-1)+1*3^(d-1)
  rw [Nat.mul_add,←Nat.mul_assoc (2^(d-1)) 2,c]
  omega

theorem interior (v : r≤d) (l : 2≤r) (h : r≤7) (t : m≤2^d)
    (g : 2^(d-r+1)*q+2*w<4^(d-r)) : Room d r m q w := by
  have u := Nat.mul_le_mul_left (2^(d-r)) t
  have y : 2^(d-r)*2^d=2^r*4^(d-r) := by
    simpa only [show r+(d-r)=d by omega] using Thrush.binary r (d-r)
  have z := Nat.mul_le_mul_right (4^(d-r)) (Treepipit.gap l h)
  rw [Nat.add_mul,Nat.one_mul] at z
  left
  rw [Nat.pow_succ] at g
  rw [Nat.mul_add,←Nat.mul_assoc (2^(d-r)) 2]
  omega

theorem free (v : r≤d) (l : 1≤r) (h : r≤7) (t : m≤2^d) :
    Room d r m 0 0 := by
  by_cases a : r=1
  · subst r
    exact one_axis v t (by simpa using Nat.pow_pos (a:=3) (by decide) (n:=d-1))
  exact interior v (by omega) h t
    (by simpa using Nat.pow_pos (a:=4) (by decide) (n:=d-r))

theorem widen (v : m≤s) (y : q≤b) (z : w≤c) (p : Room d r s b c) : Room d r m q w := by
  have u := Nat.mul_le_mul_left (2^(d-r)) (show m+2*q≤s+2*b by omega)
  unfold Room at p ⊢
  dsimp only at p ⊢
  omega

end Ternary.Bristlebird
