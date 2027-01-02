import Ternary.KolkwitziaExponentBinary

/-! The new binary moment order is 1610 instead of 584115552290. -/
namespace Ternary.KolkwitziaExponent
open Cycle Lift
set_option maxHeartbeats 19550000
set_option maxRecDepth 19556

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
open KolkwitziaVolume
open KolkwitziaBlend

theorem shared_rule : Rule 3 1610 (expense 2 161 5) :=
  binary (by decide : 4<5) (by decide : FreesiaScale.cost 5*16<161)

theorem gain : 3*1610=4830 ∧ 362804690*4830 < FreesiaDemand.exponent 3 := by
  rw [FreesiaGain.powers.2]
  decide

end Ternary.KolkwitziaExponent
