import Ternary.LantanaPackIndex

/-! Freeze the leading table simultaneously at every index. -/
namespace Ternary.LantanaRecord
open Cycle Lift
set_option maxHeartbeats 19730000
set_option maxRecDepth 19736

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t g s c : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLayer KolkwitziaBridge KolkwitziaSubset KolkwitziaSelect
open LantanaPrune
open LantanaRepresentatives
open LantanaBudget
open LantanaPack

def tax (c g q : Nat) := (c^g)^(q*q)

theorem together (X : List α) (P : List α → Prop) (I : List γ) (x : List α)
    (k : Nat) {C : List β} {f : γ → InkAt α β} (v : ∀ i, Coloured C (f i)) :
    ∃ R, (∀ i ∈ I, Fixed x P R (f i)) ∧ amount X k (common P x) ≤
      tax C.length I.length x.length * amount X k R := by
  obtain ⟨R,h,e⟩ := FreesiaTable.freeze X k x P _ (stack_colour v I)
  rw [sample_card] at e
  exact ⟨R,fun _ hi => stack_fixed h hi,e⟩

end Ternary.LantanaRecord
