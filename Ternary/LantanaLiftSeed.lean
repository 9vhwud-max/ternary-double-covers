import Ternary.LantanaTransitionIteration

/-! One indexed label and no initial allowance count exactly the aligned arrays. -/
namespace Ternary.LantanaLift
open Cycle Lift
set_option maxHeartbeats 19850000
set_option maxRecDepth 19856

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

theorem seed (P : List α → Prop) (f : InkAt α β) (k : Nat) :
    Allow k 0 P [()] (fun _ => f) (fun A => test (Aligned P f A)) := by
  intro A _ _
  simp only [LantanaGrid.score,total_cons,total_nil,Nat.zero_add,Nat.add_zero,Nat.le_refl]

end Ternary.LantanaLift
