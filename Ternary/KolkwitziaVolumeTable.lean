import Ternary.KolkwitziaProportionPositive

/-! Combine the two powers of the palette into a single exponent. -/
namespace Ternary.KolkwitziaVolume
open Cycle Lift
set_option maxHeartbeats 19530000
set_option maxRecDepth 19536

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
open KolkwitziaProportion

def letters (q t : Nat) := q*q*(t*2)+q*(2*FreesiaScale.cost t)

theorem expense_formula (c q t : Nat) :
    expense c q t =
    FreesiaScale.cost q * FreesiaScale.cost t * c^letters q t := by
  unfold expense KolkwitziaUniform.headCost middleCost lastCost toll letters
  rw [Nat.pow_add,Nat.pow_mul c (q*q),Nat.pow_mul c q (2*FreesiaScale.cost t)]
  ac_rfl

end Ternary.KolkwitziaVolume
