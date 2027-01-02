import Ternary.KolkwitziaBlendClassic

/-! Turn the shared table into a binary rule for any admissible pair of widths. -/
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

theorem binary (many : 4<t) (wide : FreesiaScale.cost t*16<q) :
    Rule 3 (q*(t*2)) (expense 2 q t) := by
  have ht : 2≤t := by omega
  have a := FreesiaBound.cost_pos ht
  have hq : 2≤q := by omega
  refine ⟨Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by decide)),
    expense_pos (by decide) hq ht,?_⟩
  intro α X P f hX v
  exact KolkwitziaProportion.three X P hX v many wide

end Ternary.KolkwitziaExponent
