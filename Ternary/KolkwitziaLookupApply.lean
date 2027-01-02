import Ternary.KolkwitziaLookupTable

/-! Equality of tables suffices at the missing letter. -/
namespace Ternary.KolkwitziaLookup
open Cycle Lift
set_option maxHeartbeats 19300000
set_option maxRecDepth 19306

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaArrows

theorem apply_letter {f : InkAt α β} {y : List α} {z w a b : α}
    (h : traceWord f y z=traceWord f y w) (ha : a ∈ y) (hb : b ∈ y) (e : a≠b) :
    f [a,z] b=f [a,w] b := by
  unfold traceWord at h
  exact read_vec h (member ha hb e)

end Ternary.KolkwitziaLookup
