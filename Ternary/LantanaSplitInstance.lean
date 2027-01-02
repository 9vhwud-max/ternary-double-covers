import Ternary.LantanaSplitUpdate

/-! Preserve the allowance when taking a common table class. -/
namespace Ternary.LantanaSplit
open Cycle Lift
set_option maxHeartbeats 19780000
set_option maxRecDepth 19786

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

theorem instance_cut (X : List α) (x : List α)
    {P : List α → Prop} {I : List γ} {f : γ → InkAt α β}
    {C : List β} {W : List (List α) → Nat} (v : ∀ i, Coloured C (f i))
    (a : Allow (k+1) s P I f W) :
    ∃ R, Allow k (spend C.length k x.length I.length s) R
      (product I x) (descend f) (slide W x) ∧
      amount X k (common P x) ≤ LantanaRecord.tax C.length I.length x.length * amount X k R := by
  obtain ⟨R,h,e⟩ := together X P I x k v
  exact ⟨R,step v h a,e⟩

end Ternary.LantanaSplit
