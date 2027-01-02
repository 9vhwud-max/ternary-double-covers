import Ternary.KolkwitziaSubsetForward

/-! Homogeneity is inherited by any sublist. -/
namespace Ternary.KolkwitziaSelect
open Cycle Lift
set_option maxHeartbeats 19420000
set_option maxRecDepth 19426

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

theorem inherit_fixed {x u : List α} {P R : List α → Prop} {f : InkAt α β}
    (hx : Fixed x P R f) (sub : u ⊆ x) : Fixed u P R f := by
  constructor
  · exact fun t ht a ha => hx.1 t ht a (sub ha)
  · exact fun t ht s hs a ha b hb => hx.2 t ht s hs a (sub ha) b (sub hb)

end Ternary.KolkwitziaSelect
