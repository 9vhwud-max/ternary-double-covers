import Ternary.WhitetailEight

/-! Comparing the eight-axis formula against all smaller sources. -/
namespace Ternary.Sunlark
open Lower Chart
set_option maxHeartbeats 5670000
set_option maxRecDepth 5676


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

theorem powers {k : Nat} (h : 2≤k) :
    30*3^k≤19*4^k ∧ 1653*3^k≤1152*4^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : 2≤k
    · have := ih e
      rw [Nat.pow_succ,Nat.pow_succ]
      omega
    rw [show k=1 from by omega]
    decide

theorem single {m k : Nat} (a : 2≤k)
    (h : 2*4^(k+7)+3^(k+7)≤2^(k+7)*m) :
    247*4^k+30*3^k≤2^k*m := by
  have u := (powers a).2
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_add,Nat.mul_comm (2^k) (2^7),Nat.mul_assoc (2^7)] at h
  omega

theorem small {m k : Nat} (a : 2≤k) (h : 133*2^(8+k)≤128*m) :
    247*4^k+30*3^k≤2^k*m := by
  have u := (powers a).1
  have v := Nat.mul_le_mul_left (2^k) h
  rw [Nat.mul_left_comm _ 133,Thrush.binary,Nat.mul_left_comm _ 128] at v
  omega

end Ternary.Sunlark
