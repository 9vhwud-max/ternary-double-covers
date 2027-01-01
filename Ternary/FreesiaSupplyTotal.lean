import Ternary.FreesiaInvoiceTally

/-! Sum the payment over all binary arrays. -/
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
theorem resources (h : Double L) (r : Nat) :
    d*Brant.tally (countCubes L r) ≤
      d^(2*r)*budgetAt (2*r) d (mass L) (tailCount L r) := by
  apply Nat.le_trans _ (total_bill h (2*r) r)
  apply Nat.mul_le_mul_left
  rw [←flatten_sum (dirs d) (fun t => billAt L r t (2*r)) r 2]
  let X := sample r (sample 2 (dirs d))
  let f := fun (A : List (List (Fin d))) (c : Window d) =>
    test (Good L c A)
  change Brant.tally (fun c => total X (fun A => f A c)) ≤ _
  rw [tally_sum X f]
  exact total_le X _ _ (fun A ha =>
    expense L (sample_wide ha) (sample_len ha))

end Ternary.FreesiaSupply
