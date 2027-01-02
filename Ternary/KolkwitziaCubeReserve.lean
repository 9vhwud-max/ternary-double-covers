import Ternary.KolkwitziaGrowthGap

/-! A positive rule coefficient pays automatically for a sufficiently heavy tail. -/
namespace Ternary.KolkwitziaCube
open Cycle Lift
set_option maxHeartbeats 19580000
set_option maxRecDepth 19586

open Lower Chart Plover Heron Brant Cormorant Dotterel
open FreesiaPaint FreesiaBinary FreesiaSame FreesiaWitness FreesiaSlice
open KolkwitziaBlend
variable {d n r q F u M H : Nat} {L : List (Box d)}
open KolkwitziaAmount
open KolkwitziaGrowth

theorem reserve (v : Rule r q F) (hr : 0<r) (d M H : Nat) :
    3*M+2*d*H ≤ F * budgetAt (2*r) d M H := by
  apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ v.2.1)
  have f : 3≤Dotterel.fee (2*r) := by
    have g := Nat.le_mul_of_pos_right (3*(2*r)) (show 0<8^(2*r) from Nat.pow_pos (by decide))
    unfold Dotterel.fee
    omega
  have w : 2≤4^(2*r) := by
    have a := Nat.pow_le_pow_right (by decide : 0<4) (by omega : 1≤2*r)
    omega
  rw [Nat.mul_assoc 2 d H]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ f) (Nat.mul_le_mul_right _ w)

end Ternary.KolkwitziaCube
