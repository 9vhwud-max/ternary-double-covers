import Ternary.LantanaGridProduct

/-! Adding a binary row preserves the array shape. -/
namespace Ternary.LantanaFaces
open Cycle Lift
set_option maxHeartbeats 19750000
set_option maxRecDepth 19756

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t g s c : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLayer KolkwitziaBridge KolkwitziaSubset KolkwitziaSelect
open LantanaPrune
open LantanaRepresentatives
open LantanaBudget
open LantanaPack
open LantanaRecord
open LantanaGrid

theorem extra_row {A : List (List α)} (w : Rows 2 A) (a b : α) :
    Rows 2 ([a,b]::A) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|h
  · rfl
  exact w _ h

end Ternary.LantanaFaces
