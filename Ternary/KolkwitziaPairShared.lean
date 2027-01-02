import Ternary.KolkwitziaPairSurplus

/-! Pay every common table collision with one or more pairs of pairs. -/
namespace Ternary.KolkwitziaPair
open Cycle Lift
set_option maxHeartbeats 19460000
set_option maxRecDepth 19466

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

theorem shared (X : List α) {C : List β} {f : InkAt α β} {x y : List α}
    {P R : List α → Prop} (v : Coloured C f) (hx : Fixed x P R f)
    (many : C.length^2<y.length) (wide : FreesiaScale.cost y.length*C.length^4<x.length) :
    over X (accepts R y) (fun z w => test
      (traceWord (bundle f x) y z=traceWord (bundle f x) y w)) ≤
    over X (accepts R y) (receipt P f x y) := by
  apply over_mono
  intro z hz w hw
  by_cases e : traceWord (bundle f x) y z=traceWord (bundle f x) y w
  · rw [yes e]
    exact earned v hx many wide hz hw e
  rw [no e]
  exact Nat.zero_le _

end Ternary.KolkwitziaPair
