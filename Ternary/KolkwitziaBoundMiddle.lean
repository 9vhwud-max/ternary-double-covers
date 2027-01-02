import Ternary.KolkwitziaBoundPairs

/-! Exchange the sum over heads with the sum over middle pairs. -/
namespace Ternary.KolkwitziaBound
open Cycle Lift
set_option maxHeartbeats 19440000
set_option maxRecDepth 19446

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

theorem pairs_bound {C : List β} {f : InkAt α β} {x : List α} {P R : List α → Prop}
    (v : Coloured C f) (hx : Fixed x P R f) (y : List α) (z w : α) :
    total x (fun a => hitPair R y (restrictLabel f a) z w) ≤
    FreesiaScale.cost y.length*C.length^4 + x.length*receipt P f x y z w := by
  unfold hitPair receipt
  rw [forward_swap]
  exact forward_upper y _ _ _ _ (fun i j => four v hx i j z w)

end Ternary.KolkwitziaBound
