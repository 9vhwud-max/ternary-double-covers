import Ternary.FreesiaIndexLarge

/-! Compare the gap with five times the volume. -/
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
theorem short_tail (h : Double L) (hd : 0<d) (hr : 0<r)
    (light : 3*mass L+2*d*tailCount L r≤4^d) :
    d*mass L*(5*4^d)^exponent r ≤
    (weight r*d*mass L)^exponent r *
      (FreesiaRank.factor r 2 * budgetAt (2*r) d (mass L) (tailCount L r)) := by
  have e : 5*4^d ≤ gap d (mass L) (tailCount L r) := by unfold gap; omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _))
  apply Nat.le_trans (residual h hd hr)
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))) _)

end Ternary.FreesiaIndex
