import Ternary.ScarletwingScale

/-! The seven-axis test pays every intermediate cut of order two through six. -/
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
theorem transfer (h : r+s=7) (a : 2≤r) (v : 1≤s) (n : 3≤k)
    (l : 1≤c) (z : Total k 7 c q w < 4^k+19*3^k) :
    Total (k+s) r 2 q w<Gain r (k+s) := by
  have p : 0<r*(3+s)*2^s := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.two_pow_pos _)
  have u := Nat.lt_of_le_of_lt (grow v l n) (Nat.mul_lt_mul_of_pos_left z p)
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le u (margin h a v n))

theorem raw (y : d=r+k) (t : m≤2^d) (p : 2^r≤Treepipit.value r)
    (z : Total k r 2 q w<Gain r k) :
    Toll d r m 2 ((d-r)*(r*Cost (d-r) 2 q w)) := by
  have u := Nat.mul_le_mul_left (2^k) t
  rw [y,Thrush.binary] at u
  have v := Nat.mul_le_mul_right (4^k) p
  unfold Total Gain at z
  rw [Nat.sub_mul] at z
  left
  rw [show d-r=k by omega]
  exact ⟨rfl,by omega⟩

theorem through_six (y : d=7+k) (t : m≤2^d) (n : 3≤k)
    (l : 1≤c) (z : Total k 7 c q w < 4^k+19*3^k) (a : 2≤r) (v : r≤6) :
    Toll d r m 2 ((d-r)*(r*Cost (d-r) 2 q w)) := by
  have b := transfer (r:=r) (s:=7-r) (by omega) a (by omega) n l z
  have := Treepipit.gap a (by omega)
  exact raw (by omega) t (by omega) b

end Ternary.Scarletwing
