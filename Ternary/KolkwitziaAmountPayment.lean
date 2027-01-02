import Ternary.KolkwitziaAmountVolume

/-! Average the rule over windows and apply the actual array budget. -/
namespace Ternary.KolkwitziaAmount
open Cycle Lift
set_option maxHeartbeats 19560000
set_option maxRecDepth 19566

open Lower Chart Plover Heron Brant Cormorant Dotterel
open FreesiaPaint FreesiaBinary FreesiaSame FreesiaWitness FreesiaSlice
open KolkwitziaBlend
variable {d n r q F u M H : Nat} {L : List (Box d)}

theorem payment (v : Rule r q F) (h : Double L) (hd : 0<d) :
    d * Brant.tally (fun y => tickets L r y ^ q) ≤
      (d^r)^q*(F * budgetAt (2*r) d (mass L) (tailCount L r)) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<d^(2*r) from Nat.pow_pos hd)
  have a := Nat.mul_le_mul_left d (volume v L hd)
  have b := Nat.mul_le_mul_left ((d^r)^q*F) (FreesiaSupply.resources h r)
  exact calc
    _ = d*(d^(2*r)*Brant.tally (fun y => tickets L r y ^ q)) := by ac_rfl
    _ ≤ _ := a
    _ = _ := by ac_rfl
    _ ≤ _ := b
    _ = _ := by ac_rfl

end Ternary.KolkwitziaAmount
