import Ternary.FreesiaGainSix

/-! Normalize by the inverse-linear scale. -/
namespace Ternary.FreesiaTailCost
open Cycle Lift
set_option maxHeartbeats 17520000
set_option maxRecDepth 17526

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs FreesiaScale
variable {L : List (Box d)} {c : Window d}
open FreesiaRank FreesiaSupply FreesiaSlice
variable {M W H B U F E T Z p : Nat}
open FreesiaTrim
open FreesiaDemand
open FreesiaBound
open FreesiaIndex
open FreesiaLimit
open FreesiaExact
open FreesiaGain
theorem ratio {a : Nat} (hw : 0<W) (u : d*M≤a*W)
    (e : d*M*(5*W)^p≤(B*d*M)^p*(F*Z)) :
    5^p*d*M ≤ (B*a)^p*F*Z := by
  have g : B*d*M≤B*a*W := by
    rw [Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left B u
  have t := Nat.le_trans e (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left g p))
  rw [Nat.mul_pow 5,Nat.mul_pow (B*a)] at t
  apply Nat.le_of_mul_le_mul_right _ (show 0<W^p from Nat.pow_pos hw)
  exact calc
    _ = d*M*(5^p*W^p) := by ac_rfl
    _ ≤ _ := t
    _ = _ := by ac_rfl

end Ternary.FreesiaTailCost
