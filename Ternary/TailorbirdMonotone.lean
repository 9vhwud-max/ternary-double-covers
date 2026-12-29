import Ternary.ScarletwingTests

/-! A fixed mixed region in all dimensions ten and above. -/
namespace Ternary.Tailorbird
open Lower Chart
set_option maxHeartbeats 3710000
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
open Scarletwing
theorem step (a : 2≤k) : Total (k+1) r c q w≤3*Total k r c q w := by
  have y : Cost (k+1) c q w≤2*Cost k c q w := by
    unfold Cost
    rw [Nat.pow_succ,Nat.mul_add,Nat.mul_comm (2^k) 2,Nat.mul_assoc]
    omega
  have u := Nat.mul_le_mul_left (k+1) (Nat.mul_le_mul_left r y)
  have v := Nat.mul_le_mul_right (r*Cost k c q w) (show (k+1)*2≤3*k by omega)
  unfold Total
  rw [←Nat.mul_assoc 3]
  exact Nat.le_trans u (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) v)

theorem lift_pair (n : 10≤d) (a : Paired d q w) : Paired (d+1) q w := by
  obtain ⟨y,z⟩ := a
  constructor
  · rw [show d+1-1=d-1+1 by omega,Nat.pow_succ]
    have b := step (r:=1) (q:=q) (w:=w) (c:=2) (k:=d-1) (by omega)
    omega
  rw [show d+1-7=d-7+1 by omega,Nat.pow_succ,←Nat.mul_assoc]
  have b := step (r:=7) (q:=q) (w:=w) (c:=1) (k:=d-7) (by omega)
  omega

theorem all_pairs (n : 10≤d) (a : 8*q+w≤25) : Paired d q w := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le n
  clear n
  induction k with
  | zero =>
    constructor
    · change 9*(1*(512*q+2*w))<19683;omega
    change 3*(7*(8*q+1*w))<540;omega
  | succ k ih => exact lift_pair (Nat.le_add_right 10 k) ih

theorem examples :
    Direct 10 3 1 ∧ Direct 11 4 0 ∧ Direct 12 5 0 ∧
    Direct 16 19 0 ∧ Direct 20 116 0 ∧ Direct 24 486 0 := by decide +kernel

end Ternary.Tailorbird
