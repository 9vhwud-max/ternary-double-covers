import Ternary.RidgetailBound

/-! Uniform comparison with the prices on one to seven axes. -/
namespace Ternary.Variedwing
open Lower Chart
set_option maxHeartbeats 5710000
set_option maxRecDepth 5716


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
open Whitetail

theorem compare_powers {k : Nat} (a : 2≤k) :
    29*3^k≤18*4^k ∧ 1525*3^k≤1024*4^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : 2≤k
    · have := ih e
      rw [Nat.pow_succ,Nat.pow_succ]
      omega
    rw [show k=1 from by omega]
    decide

theorem compare_small (a : 2≤k) (l : 1≤r) (u : r≤7) :
    2^(8-r)*(248*4^k+29*3^k)≤
      Chattybird.base r*4^(k+(8-r))+Chattybird.bonus r*3^(k+(8-r)) := by
  have p := compare_powers a
  rw [Nat.pow_add,Nat.pow_add]
  by_cases s : r=1
  · subst r
    change 128*(248*4^k+29*3^k)≤2*(4^k*16384)+1*(3^k*2187)
    omega
  have v : 266*2^(8-r)≤Chattybird.base r*4^(8-r) :=
    (by decide +kernel : ∀ i : Fin 8, 2≤i.val →
        266*2^(8-i.val)≤Chattybird.base i.val*4^(8-i.val)) ⟨r,by omega⟩ (by omega : 2≤r)
  have e := Nat.mul_le_mul_left (4^k) v
  have t := Nat.mul_le_mul_left (2^(8-r)) (by omega :
    248*4^k+29*3^k≤266*4^k)
  rw [Nat.mul_comm 266,←Nat.mul_assoc, Nat.mul_comm (4^k) (2^(8-r)),
      Nat.mul_assoc,Nat.mul_comm (4^k) 266,Nat.mul_left_comm (4^k) (Chattybird.base r)] at e
  exact Nat.le_trans (Nat.le_trans t e) (Nat.le_add_right _ _)

end Ternary.Variedwing
