import Ternary.LantanaLadderBinary

/-! Apply the schedule directly to any exact double cover. -/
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

theorem transfer {L : List (Box d)} {u : List Nat}
    (e : enough 2 u 1 0) (h : Double L) (hd : 0<d) :
    d*mass L*(5*4^d)^((u.length+1)*LantanaBound.power u) ≤
    (FreesiaIndex.weight (u.length+1)*d*mass L)^((u.length+1)*LantanaBound.power u) *
    (LantanaBound.factor 2 u 1*budgetAt (2*(u.length+1)) d (mass L)
      (tailCount L (u.length+1))) :=
  KolkwitziaCube.uniform (binary e) h hd (Nat.succ_pos _)

end Ternary.LantanaLadder
