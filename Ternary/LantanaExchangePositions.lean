import Ternary.LantanaWalkTotal

/-! Sum the individual head allowances before changing the index set. -/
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

theorem positions {I : List γ} {f : γ → InkAt α β} {R P : List α → Prop}
    {A : List (List α)} {x : List α} {C : List β}
    (v : ∀ i, Coloured C (f i)) (h : ∀ i ∈ I, Fixed x P R (f i))
    (w : Rows 2 A) (l : A.length=k) :
    score R (product I x) (descend f) A ≤
    I.length*C.length^(2*k) + total I (fun i => forward (price P (f i) A) x) := by
  rw [score_product]
  have e := total_le I _ _ (fun i hi => heads w l (v i) (h i hi))
  rw [total_plus,total_const,Nat.mul_comm _ I.length] at e
  exact e

end Ternary.LantanaExchange
