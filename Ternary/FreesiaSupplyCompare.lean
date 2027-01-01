import Ternary.FreesiaSupplyTotal

/-! Clear the sampled row count from both sides. -/
namespace Ternary.FreesiaSupply
open Cycle Lift
set_option maxHeartbeats 17390000
set_option maxRecDepth 17396

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPaint FreesiaRecord FreesiaRank FreesiaCube
variable {L : List (Box d)} {c : Window d} {A : List (List (Fin d))}
open FreesiaBinary
open FreesiaSame
open FreesiaChoose
open FreesiaPaid
open FreesiaWitness
open FreesiaInvoice
theorem account (h : Double L) (hd : 0<d) (r : Nat) :
    d * Brant.tally (fun v => tickets L r v ^ rank r 2) ≤
      (d^r)^(rank r 2)*(FreesiaRank.factor r 2 *
        budgetAt (2*r) d (mass L) (tailCount L r)) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<d^(2*r) from Nat.pow_pos hd)
  have a := Nat.mul_le_mul_left d (mass_grid L r hd)
  have b := Nat.mul_le_mul_left ((d^r)^(rank r 2)*FreesiaRank.factor r 2) (resources h r)
  exact calc
    _ = d*(d^(2*r)*Brant.tally (fun v => tickets L r v ^ rank r 2)) := by ac_rfl
    _ ≤ _ := a
    _ = _ := by ac_rfl
    _ ≤ _ := b
    _ = _ := by ac_rfl

end Ternary.FreesiaSupply
