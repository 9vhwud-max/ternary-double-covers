import Ternary.KolkwitziaBlendRule

/-! The earlier palette recurrence satisfies the same interface. -/
namespace Ternary.KolkwitziaBlend
open Cycle Lift
set_option maxHeartbeats 19540000
set_option maxRecDepth 19546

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

theorem classic (r : Nat) : Rule r (FreesiaRank.rank r 2) (FreesiaRank.factor r 2) := by
  refine ⟨FreesiaRank.rank_pos _ _,FreesiaBound.factor_pos _ (by decide),?_⟩
  intro α X P f hX v
  exact FreesiaCube.supersaturate X P f FreesiaBinary.palette r hX v

end Ternary.KolkwitziaBlend
