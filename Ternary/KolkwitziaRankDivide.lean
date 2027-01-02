import Ternary.KolkwitziaCubeUniform

/-! Remove the marked mass under a relative tail bound. -/
namespace Ternary.KolkwitziaRank
open Cycle Lift
set_option maxHeartbeats 19590000
set_option maxRecDepth 19596

open Lower Chart Plover Heron Brant Cormorant Dotterel
open FreesiaPaint FreesiaBinary FreesiaSame FreesiaWitness FreesiaSlice
open KolkwitziaBlend
variable {d n r q F u M H : Nat} {L : List (Box d)}
open KolkwitziaAmount
open KolkwitziaGrowth
open KolkwitziaCube

def tariff (r F u : Nat) := F*(Dotterel.fee (2*r)+4^(2*r)*u)

theorem divide (hm : 0<M) (hs : d*H≤u*M)
    (e : d*M*(5*4^d)^(r*q) ≤
      (FreesiaIndex.weight r*d*M)^(r*q) * (F * budgetAt (2*r) d M H)) :
    d*(5*4^d)^(r*q) ≤ (FreesiaIndex.weight r*d*M)^(r*q) * tariff r F u := by
  have b : budgetAt (2*r) d M H ≤ (Dotterel.fee (2*r)+4^(2*r)*u)*M := by
    unfold budgetAt
    rw [Nat.add_mul,Nat.mul_assoc (4^(2*r))]
    exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ hs)
  apply Nat.le_of_mul_le_mul_right _ hm
  unfold tariff
  exact calc
    _ = d*M*(5*4^d)^(r*q) := by ac_rfl
    _ ≤ _ := e
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left F b)
    _ = _ := by ac_rfl

end Ternary.KolkwitziaRank
