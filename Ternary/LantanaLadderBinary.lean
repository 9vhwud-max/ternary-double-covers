import Ternary.LantanaLiftSupersaturation

/-! Every admissible binary schedule supplies a rule. -/
namespace Ternary.LantanaLadder
open Cycle Lift
set_option maxHeartbeats 19860000
set_option maxRecDepth 19866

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
open LantanaTransition
open LantanaLift

theorem binary {u : List Nat} (e : enough 2 u 1 0) :
    KolkwitziaBlend.Rule (u.length+1) (LantanaBound.power u) (LantanaBound.factor 2 u 1) := by
  refine ⟨power_pos e, factor_pos (by decide) e,?_⟩
  intro α X P f hX v
  exact supersaturate X P f FreesiaBinary.palette hX v e

end Ternary.LantanaLadder
