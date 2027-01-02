import Ternary.KolkwitziaPairShared

/-! The palette cost of sharing enters only once in the coefficient. -/
namespace Ternary.KolkwitziaTail
open Cycle Lift
set_option maxHeartbeats 19470000
set_option maxRecDepth 19476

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

theorem pointwise (X : List α) {C : List β} {f : InkAt α β} {x y : List α}
    {P R : List α → Prop} (v : Coloured C f) (hx : Fixed x P R f)
    (many : C.length^2<y.length) (wide : FreesiaScale.cost y.length*C.length^4<x.length) :
    amount X 1 (common R y)^2 ≤ toll (C.length^x.length) y.length *
      total X (fun z => total X (receipt P f x y z)) := by
  have a := same_table X (accepts R y) y (packed v x)
  rw [sample_card] at a
  rw [amount_one]
  exact Nat.le_trans a (Nat.mul_le_mul_left _ (Nat.le_trans (shared X v hx many wide)
    (over_drop X _ _)))

end Ternary.KolkwitziaTail
