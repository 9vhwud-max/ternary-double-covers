import Ternary.KolkwitziaEntryMatch

/-! A matching pair of middle positions carries one unit. -/
namespace Ternary.KolkwitziaEntry
open Cycle Lift
set_option maxHeartbeats 19370000
set_option maxRecDepth 19376

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLookup KolkwitziaScore KolkwitziaSquare
open KolkwitziaEqual
open KolkwitziaCommon
open KolkwitziaWinner

theorem middle {f : InkAt α β} {y : List α} {R : List α → Prop}
    {z w : α} {C : List β} (v : Coloured C f) (many : C.length^2<y.length)
    (hz : accepts R y z) (hw : accepts R y w)
    (h : traceWord f y z=traceWord f y w) :
    1 ≤ forward (price R f [[z,w]]) y := by
  apply buy_pair _ (signature f [[z,w]]) y (sample 2 C)
    (fun a _ => signature_in v [[z,w]] a)
  · rw [sample_card]
    exact many
  intro a ha b hb s
  rw [FreesiaMatched.price,yes (restore_two hz hw h ha hb s)]
  decide

end Ternary.KolkwitziaEntry
