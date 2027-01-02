import Ternary.KolkwitziaProportionThree

/-! The coefficient is positive for an inhabited palette. -/
namespace Ternary.KolkwitziaProportion
open Cycle Lift
set_option maxHeartbeats 19520000
set_option maxRecDepth 19526

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLookup KolkwitziaScore KolkwitziaSquare
open KolkwitziaEqual
open KolkwitziaCommon
open KolkwitziaWinner
open KolkwitziaEntry
open KolkwitziaRecord
open KolkwitziaLayer
open KolkwitziaBridge
open KolkwitziaSubset
open KolkwitziaSelect
open KolkwitziaSum
open KolkwitziaBound
open KolkwitziaCharge
open KolkwitziaPair
open KolkwitziaTail
open KolkwitziaPaid
open KolkwitziaDual
open KolkwitziaCash
open KolkwitziaUniform

theorem expense_pos {c : Nat} (hc : 0<c) (hq : 2≤q) (ht : 2≤t) :
    0<expense c q t := by
  unfold expense KolkwitziaUniform.headCost middleCost lastCost toll
  exact Nat.mul_pos (FreesiaBound.cost_pos hq)
    (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos hc))
      (Nat.mul_pos (FreesiaBound.cost_pos ht) (Nat.pow_pos (Nat.pow_pos hc))))

end Ternary.KolkwitziaProportion
