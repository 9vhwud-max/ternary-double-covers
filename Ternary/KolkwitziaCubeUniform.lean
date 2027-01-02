import Ternary.KolkwitziaCubeReserve

/-! One unconditional inequality works for any binary rule. -/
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

theorem uniform (v : Rule r q F) (h : Double L) (hd : 0<d) (hr : 0<r) :
    d*mass L*(5*4^d)^(r*q) ≤
    (FreesiaIndex.weight r*d*mass L)^(r*q) *
      (F * budgetAt (2*r) d (mass L) (tailCount L r)) := by
  rcases Nat.le_total (3*mass L+2*d*tailCount L r) (4^d) with t|t
  · have e : 5*4^d ≤ gap d (mass L) (tailCount L r) := by unfold gap; omega
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _))
    apply Nat.le_trans (residual v h hd hr)
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))) _)
  exact FreesiaIndex.ample_tail (FreesiaDemand.cover_mass h hd)
    (Nat.le_trans t (reserve v hr _ _ _)) (Nat.mul_pos hr v.1) (Nat.le_max_left _ _)

end Ternary.KolkwitziaCube
