import Ternary.KolkwitziaSelectFixed

/-! Individually aligned labels form an aligned vector on a nonempty list. -/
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

theorem bundle_ok {f : InkAt α β} {x : List α} {R : List α → Prop}
    {A : List (List α)} (h : 0<x.length)
    (ok : ∀ a ∈ x, Aligned R (restrictLabel f a) A) :
    Aligned R (bundle f x) A := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil x (List.ne_nil_of_length_pos h)
  refine ⟨(ok a ha).1,?_⟩
  intro i hi t ht u hu mt mu
  unfold bundle
  apply List.map_congr_left
  exact fun b hb => (ok b hb).2 i hi t ht u hu mt mu

end Ternary.KolkwitziaSelect
