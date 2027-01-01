import Ternary.FreesiaBoundReserve

/-! Pay a fixed lower power when the tail is already sufficient. -/
namespace Ternary.FreesiaIndex
open Cycle Lift
set_option maxHeartbeats 17480000
set_option maxRecDepth 17486

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs FreesiaScale
variable {L : List (Box d)} {c : Window d}
open FreesiaRank FreesiaSupply FreesiaSlice
variable {M W H B U F E T Z p : Nat}
open FreesiaTrim
open FreesiaDemand
open FreesiaBound
def weight (r : Nat) := max 5 (4*(2^r-2))

theorem ample_tail (hw : W≤d*M) (big : W≤Z) (hp : 0<p) (hb : 5≤B) :
    d*M*(5*W)^p ≤ (B*d*M)^p*Z := by
  cases p with
  | zero => contradiction
  | succ p =>
    have g : 5*W ≤ B*d*M := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul hb hw
    have f : 5*(d*M) ≤ B*d*M := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hb
    rw [Nat.pow_succ,Nat.pow_succ]
    exact calc
      _ = (5*W)^p * (5*(d*M)) * W := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left g p) f) big

end Ternary.FreesiaIndex
