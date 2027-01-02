import Ternary.KolkwitziaUniformTwo

/-! Define the coefficient paid for a frozen leading word. -/
namespace Ternary.KolkwitziaUniform
open Cycle Lift
set_option maxHeartbeats 19510000
set_option maxRecDepth 19516

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLookup KolkwitziaScore KolkwitziaSquare
open KolkwitziaEqual
open KolkwitziaCommon
open KolkwitziaWinner
open KolkwitziaEntry
open KolkwitziaRecord
open KolkwitziaLayer
open KolkwitziaBridge
open KolkwitziaSubset
open KolkwitziaSelect
open KolkwitziaSum
open KolkwitziaBound
open KolkwitziaCharge
open KolkwitziaPair
open KolkwitziaTail
open KolkwitziaPaid
open KolkwitziaDual
open KolkwitziaCash

def headCost (c q t : Nat) := (c^(q*q))^(t*2)*middleCost c q t

theorem head_bound (X : List α) (P : List α → Prop) {C : List β} {f : InkAt α β}
    (hX : 0<X.length) (v : Coloured C f) (many : C.length^2<t)
    (wide : FreesiaScale.cost t*C.length^4<q) :
    KolkwitziaDual.Point X P 2 q (t*2) (headCost C.length q t)
      (fun A => test (Aligned P f A)) := by
  intro x hx
  obtain ⟨R,hr,e⟩ := freeze X 2 x P C v
  have a := tail_two hX v hr many (by rw [hx]; exact wide)
  rw [hx] at a e
  exact FreesiaTail.raise_cost e a (Nat.le_refl _) rfl

end Ternary.KolkwitziaUniform
