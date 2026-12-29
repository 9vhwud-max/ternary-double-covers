import Ternary.GreylarkOrder

/-! Explicit simultaneous and adaptive deletion thresholds. -/
namespace Ternary.Greylark
open Lower Chart
set_option maxHeartbeats 3520000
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
open Goosander Pintail
def later (d : Nat) := (5*2^d-1)/256

def prior (d : Nat) := later d/(d-7)

theorem tolerances (d : Nat) : 256*later d<5*2^d ∧ 256*((d-7)*prior d)<5*2^d := by
  have l : 256*later d<5*2^d := by
    unfold later
    have := Nat.two_pow_pos d
    omega
  exact ⟨l,Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)) l⟩

theorem fixed_set (h : Double A) (s : 8≤d) (z : A.length≤2^d) :
    ∃ J : List (Fin d), J.Nodup ∧ J.length=8 ∧ Isolates A [] (prior d) J :=
  before h s z (tolerances d).2

theorem adaptive (h : Double A) (s : 8≤d) (z : A.length≤2^d) (a : D.length≤later d) :
    ∃ J : List (Fin d), J.Nodup ∧ J.length=8 ∧ Isolates A D 0 J :=
  survives h s z (by simp only [Nat.mul_zero,Nat.add_zero];exact
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 256 a) (tolerances d).1)

theorem examples :
    (prior 10,later 10)=(6,19) ∧ (prior 16,later 16)=(142,1279) ∧
    (prior 20,later 20)=(1575,20479) := by decide +kernel

end Ternary.Greylark
