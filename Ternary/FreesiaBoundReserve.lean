import Ternary.FreesiaBoundPositive

/-! The marked and heavy terms dominate the small-gap case. -/
namespace Ternary.FreesiaBound
open Cycle Lift
set_option maxHeartbeats 17470000
set_option maxRecDepth 17476

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs FreesiaScale
variable {L : List (Box d)} {c : Window d}
open FreesiaRank FreesiaSupply FreesiaSlice
variable {M W H B U F E T Z p : Nat}
open FreesiaTrim
open FreesiaDemand
theorem reserve (hr : 0<r) (d M H : Nat) :
    3*M+2*d*H ≤ FreesiaRank.factor r 2 * budgetAt (2*r) d M H := by
  apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (factor_pos r (by decide : 0<2)))
  have f : 3≤Dotterel.fee (2*r) := by
    have g := Nat.le_mul_of_pos_right (3*(2*r)) (show 0<8^(2*r) from Nat.pow_pos (by decide))
    unfold Dotterel.fee
    omega
  have v : 2≤4^(2*r) := by
    have a := Nat.pow_le_pow_right (by decide : 0<4) (by omega : 1≤2*r)
    omega
  rw [Nat.mul_assoc 2 d H]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ f) (Nat.mul_le_mul_right _ v)

end Ternary.FreesiaBound
