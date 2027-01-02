import Ternary.LantanaPointPrepare

/-! Factor the cost of the common table out of the induction hypothesis. -/
namespace Ternary.LantanaPoint
open Cycle Lift
set_option maxHeartbeats 19830000
set_option maxRecDepth 19836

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

def pointCost (c q g : Nat) (u : List Nat) :=
  LantanaRecord.tax c g q ^ power u * LantanaBound.factor c u (g*q)

theorem intermediate {X : List α} {C : List β} {u : List Nat}
    (ih : Estimate X C u) {I : List γ} {f : γ → InkAt α β} {P : List α → Prop}
    {W : List (List α) → Nat} (v : ∀ i, Coloured C (f i))
    (a : Allow ((u.length+1)+1) s P I f W) (e : enough C.length (q::u) I.length s) :
    KolkwitziaDual.Point X P (u.length+1) q (power u) (pointCost C.length q I.length u) W := by
  intro x l
  obtain ⟨R,h,b⟩ := instance_cut X x v a
  have z := ih _ _ R _ _ (descend_colour v) h (shorten e l)
  rw [product_size,l,slide_sum] at z
  rw [l] at b
  exact FreesiaTail.raise_cost b z (Nat.le_refl _) rfl

end Ternary.LantanaPoint
