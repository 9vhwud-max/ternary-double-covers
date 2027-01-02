import Ternary.LantanaExchangePositions

/-! Exchange the index sum and the pair sum and apply the old allowance. -/
namespace Ternary.LantanaExchange
open Cycle Lift
set_option maxHeartbeats 19770000
set_option maxRecDepth 19776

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

theorem pairs {P : List α → Prop} {I : List γ} {f : γ → InkAt α β}
    {W : List (List α) → Nat} (a : Allow (k+1) s P I f W)
    {A : List (List α)} (w : Rows 2 A) (l : A.length=k) (x : List α) :
    total I (fun i => forward (price P (f i) A) x) ≤
      FreesiaScale.cost x.length*s + slide W x A := by
  rw [forward_swap I x (fun i => price P (f i) A)]
  exact affine W x A _ (allowance a w l)

end Ternary.LantanaExchange
