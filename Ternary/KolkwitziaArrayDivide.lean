import Ternary.KolkwitziaArrayScale

/-! Divide by the full mass and dimension without rounding the scale. -/
namespace Ternary.KolkwitziaArray
open Cycle Lift
set_option maxHeartbeats 19630000
set_option maxRecDepth 19636

open Lower Chart Plover Heron Brant Cormorant Dotterel
open FreesiaPaint FreesiaBinary FreesiaSame FreesiaWitness FreesiaSlice
open KolkwitziaBlend
variable {d n r q F u M H : Nat} {L : List (Box d)}
open KolkwitziaAmount
open KolkwitziaGrowth
open KolkwitziaCube
open KolkwitziaRank
open KolkwitziaTower
open KolkwitziaReady
open KolkwitziaForce

theorem divide_scale {A B : Nat} (hd : 0<d) (hm : 0<M) (v : n≤d) (e : n*H≤u*M)
    (h : d*M*A ≤ B*(F*budgetAt (2*r) d M H)) :
    n*A ≤ B*tariff r F u := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hd hm)
  unfold KolkwitziaRank.tariff
  exact calc
    _ = n*(d*M*A) := by ac_rfl
    _ ≤ n*(B*(F*budgetAt (2*r) d M H)) := Nat.mul_le_mul_left _ h
    _ = B*(F*(n*budgetAt (2*r) d M H)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left B (Nat.mul_le_mul_left F (scale v e))
    _ = _ := by ac_rfl

end Ternary.KolkwitziaArray
