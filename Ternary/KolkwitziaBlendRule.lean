import Ternary.KolkwitziaVolumeExact

/-! Package a row estimate so that one transfer to actual covers works for different samplers. -/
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

def Rule (r q F : Nat) :=
  0<q ∧ 0<F ∧
  ∀ {α : Type} (X : List α) (P : List α → Prop) (f : InkAt α Bool),
    0<X.length → Coloured FreesiaBinary.palette f →
    X.length^(2*r)*amount X r P^q ≤ (X.length^r)^q*(F*cubes X r P f)

theorem allowed {F : Nat} (v : Rule r q F) : 0<q ∧ 0<F := ⟨v.1,v.2.1⟩

end Ternary.KolkwitziaBlend
