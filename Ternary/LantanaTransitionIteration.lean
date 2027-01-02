import Ternary.LantanaTransitionRow

/-! The family estimate holds for every admissible schedule. -/
namespace Ternary.LantanaTransition
open Cycle Lift
set_option maxHeartbeats 19840000
set_option maxRecDepth 19846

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
open LantanaFaces
open LantanaWalk
open LantanaExchange
open LantanaSplit
open LantanaSeat KolkwitziaPaid
open LantanaFamily
open LantanaBound
open LantanaFinal
open LantanaPoint

theorem every (X : List α) (C : List β) (u : List Nat) (hX : 0<X.length) :
    Estimate X C u := by
  induction u with
  | nil => exact base_rule X C
  | cons q u ih => exact restore hX ih q

end Ternary.LantanaTransition
