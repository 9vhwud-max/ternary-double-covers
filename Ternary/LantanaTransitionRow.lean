import Ternary.LantanaPointLift

/-! The enlarged allowance and the pointwise bound restore one row. -/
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

theorem restore {X : List α} {C : List β} {u : List Nat}
    (hX : 0<X.length) (ih : Estimate X C u) (q : Nat) : Estimate X C (q::u) := by
  intro γ I f P W s v a e
  have b := LantanaBound.next e
  have u' := LantanaPoint.intermediate ih v a e
  exact KolkwitziaCash.lift_row hX (by omega : 0<q) (power_pos b.2) u'

end Ternary.LantanaTransition
