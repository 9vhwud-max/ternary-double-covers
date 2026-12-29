import Ternary.ScarletwingEarlier

/-! Extreme cut sizes with the exact all-letter premiums. -/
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
def Direct (d q w : Nat) :=
  Total (d-1) 1 2 q w<3^(d-1) ∧
  Total (d-7) 7 2 q w<4^(d-7)+19*3^(d-7)

def Paired (d q w : Nat) :=
  Total (d-1) 1 2 q w<3^(d-1) ∧
  Total (d-7) 7 1 q w<20*3^(d-7)

instance (d q w : Nat) : Decidable (Direct d q w) := by unfold Direct;infer_instance
instance (d q w : Nat) : Decidable (Paired d q w) := by unfold Paired;infer_instance

theorem first (a : 1≤d) (t : m≤2^d)
    (h : Total (d-1) 1 2 q w<3^(d-1)) :
    Toll d 1 m 2 ((d-1)*(1*Cost (d-1) 2 q w)) := by
  apply raw (k:=d-1) (by omega) t (by decide)
  simpa only [Gain,show Treepipit.value 1=2 by rfl,show Treepipit.extra 1=1 by rfl,
    Nat.pow_one,Nat.sub_self,Nat.zero_mul,Nat.zero_add,Nat.one_mul] using h

theorem seventh (y : d=7+k) (t : m≤2^d) (a : Total k 7 2 q w < 4^k+19*3^k) :
    Toll d 7 m 2 ((d-7)*(7*Cost (d-7) 2 q w)) := by
  apply raw y t (by decide)
  simpa only [Gain,show Treepipit.value 7-2^7=1 by rfl,
    show Treepipit.extra 7=19 by rfl,Nat.one_mul] using a

theorem seventh_pair (y : d=7+k) (t : m≤2^d) (a : Total k 7 1 q w < 20*3^k) :
    Toll d 7 m 1 ((d-7)*(7*Cost (d-7) 1 q w)) := by
  have u := Nat.mul_le_mul_left (2^k) t
  rw [y,Thrush.binary] at u
  right
  rw [show d-7=k by omega]
  refine ⟨rfl,?_⟩
  change 2^k*m+k*(7*Cost k 1 q w)<128*4^k+20*3^k
  unfold Total at a
  omega

end Ternary.Scarletwing
