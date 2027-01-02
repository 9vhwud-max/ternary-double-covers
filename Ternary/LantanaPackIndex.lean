import Ternary.LantanaPackVector

/-! Equality of packed entries implies the fixed-table condition at each index. -/
namespace Ternary.LantanaPack
open Cycle Lift
set_option maxHeartbeats 19720000
set_option maxRecDepth 19726

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t g s c : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLayer KolkwitziaBridge KolkwitziaSubset KolkwitziaSelect
open LantanaPrune
open LantanaRepresentatives
open LantanaBudget

theorem stack_fixed {I : List γ} {f : γ → InkAt α β}
    {P R : List α → Prop} {x : List α}
    (h : Fixed x P R (stack I f)) {i : γ} (hi : i ∈ I) : Fixed x P R (f i) := by
  refine ⟨h.1,?_⟩
  intro t ht u hu a ha b hb
  have e := h.2 t ht u hu a ha b hb
  unfold stack at e
  exact read_vec e hi

end Ternary.LantanaPack
