import Ternary.KolkwitziaVolumeTable

/-! The explicit binary cost is a small multiplier times a single power of two. -/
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

theorem binary_values :
    FreesiaScale.cost 161=12880 ∧ FreesiaScale.cost 5=10 ∧ letters 161 5=262430 := by
  have h := FreesiaScale.cost_eq 161
  exact ⟨by omega,by decide,by decide⟩

theorem binary_cost : expense 2 161 5=128800 * 2^262430 := by
  rw [expense_formula,binary_values.1,binary_values.2.1,binary_values.2.2,
    show (12880:Nat)*10=128800 by decide]

end Ternary.KolkwitziaVolume
