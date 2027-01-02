import Ternary.KolkwitziaForceLength

/-! The array budget at any intermediate tail scale. -/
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

theorem scale (v : n≤d) (e : n*H≤u*M) :
    n*budgetAt (2*r) d M H ≤ (Dotterel.fee (2*r)+4^(2*r)*u)*(d*M) := by
  unfold budgetAt
  rw [Nat.mul_add,Nat.add_mul]
  apply Nat.add_le_add
  · exact calc
      _ = Dotterel.fee (2*r)*(n*M) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ v)
  exact calc
    _ = (4^(2*r)*d)*(n*H) := by ac_rfl
    _ ≤ (4^(2*r)*d)*(u*M) := Nat.mul_le_mul_left _ e
    _ = _ := by ac_rfl

end Ternary.KolkwitziaArray
