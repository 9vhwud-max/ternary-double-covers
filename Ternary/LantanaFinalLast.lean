import Ternary.LantanaFinalEstimate

/-! Establish the family inequality at the one-row boundary. -/
namespace Ternary.LantanaFinal
open Cycle Lift
set_option maxHeartbeats 19820000
set_option maxRecDepth 19826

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

theorem base_rule (X : List α) (C : List β) : Estimate X C [] := by
  intro γ I f P W s _ a e
  have p := end_budget X a (terminal.mp e)
  simp only [List.length_nil,Nat.zero_add,LantanaBound.power,LantanaBound.factor,Nat.pow_one,Nat.mul_one,
    Nat.one_mul]
  exact Nat.mul_le_mul_left _ p

end Ternary.LantanaFinal
