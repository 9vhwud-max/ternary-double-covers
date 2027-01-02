import Ternary.KolkwitziaBoundMiddle

/-! One common table collision can be read by each head separately. -/
namespace Ternary.KolkwitziaCharge
open Cycle Lift
set_option maxHeartbeats 19450000
set_option maxRecDepth 19456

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

theorem project_table {f : InkAt α β} {x y : List α} {z w a : α}
    (h : traceWord (bundle f x) y z=traceWord (bundle f x) y w)
    (ha : a ∈ x) :
    traceWord (restrictLabel f a) y z=traceWord (restrictLabel f a) y w := by
  unfold traceWord at *
  apply List.map_congr_left
  intro p hp
  have e := read_vec h hp
  unfold bundle at e
  exact read_vec e ha

end Ternary.KolkwitziaCharge
