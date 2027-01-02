import Ternary.KolkwitziaWinnerSupport

/-! Compare only different positions on the first row. -/
namespace Ternary.KolkwitziaWinner
open Cycle Lift
set_option maxHeartbeats 19360000
set_option maxRecDepth 19366

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLookup KolkwitziaScore KolkwitziaSquare
open KolkwitziaEqual
open KolkwitziaCommon

theorem last_same {y : List α} {z w a b : α} {f : InkAt α β}
    (h : traceWord f y z=traceWord f y w) (ha : a ∈ y) (hb : b ∈ y) (e : a≠b)
    {s u : List α} (hs : s ∈ paths [[z,w]]) (hu : u ∈ paths [[z,w]]) :
    f (a::s) b=f (a::u) b := by
  have m := apply_letter h ha hb e
  rcases last_path hs with rfl|rfl <;> rcases last_path hu with rfl|rfl <;>
    first | rfl | exact m | exact m.symm

end Ternary.KolkwitziaWinner
