import Ternary.BristlebirdSmall

/-! A uniform surplus and numerical margins in dimensions ten and eleven. -/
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
instance (d r m q w : Nat) : Decidable (Room d r m q w) := by
  unfold Room;infer_instance

theorem eight (h : d=10 ∨ d=11) (t : m≤2^d)
    (g : 2^(d-8+1)*q+2*w<(if d=10 then 84 else 12)) :
    Room d 8 m q w := by
  rcases h with rfl|rfl
  · left
    change 8*q+2*w<84 at g
    change 4*(m+2*q)+2*w<4096+84
    omega
  left
  change 16*q+2*w<12 at g
  change 8*(m+2*q)+2*w<16384+12
  omega

theorem examples :
    Room 10 1 1024 0 9841 ∧ Room 10 7 1024 0 539 ∧
    Room 10 8 1024 0 76 ∧ Room 11 8 2048 0 5 := by decide +kernel

theorem closed (p : Double A) (n : J.Nodup) (v : J.length=r)
    (l : 2≤r) (h : r≤7) (y : Leaks A D J []) :
    129*2^d ≤ 128*(A.length+2*D.length) := by
  have u := (prices_of p n v (by omega) (by omega) y).1
  have z := Nat.mul_le_mul_right (4^(d-r)) (Treepipit.rate l h)
  have e : r+(d-r)=d := by have := bounded n;omega
  have a : 2^(d-r)*2^d=2^r*4^(d-r) := by simpa only [e] using Thrush.binary r (d-r)
  rw [Nat.mul_assoc,←a,Nat.mul_assoc] at z
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (d-r))
  rw [Nat.mul_left_comm, Nat.mul_left_comm (2^(d-r)) 128]
  simp only [List.length_nil] at u
  omega

end Ternary.Bristlebird
