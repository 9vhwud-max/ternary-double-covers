import Ternary.LantanaWalkReceipt

/-! Collecting this payoff is the sampled pair sum. -/
namespace Ternary.LantanaWalk
open Cycle Lift
set_option maxHeartbeats 19760000
set_option maxRecDepth 19766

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

theorem slide_sum (X : List α) (W : List (List α) → Nat) (x : List α) (k : Nat) :
    KolkwitziaPaid.payout X k (slide W x) = KolkwitziaTail.collect X k W x := rfl

end Ternary.LantanaWalk
