import Ternary.KolkwitziaCashLift

/-! Set the cost of a jointly recorded last row. -/
namespace Ternary.KolkwitziaCash
open Cycle Lift
set_option maxHeartbeats 19500000
set_option maxRecDepth 19506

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

def lastCost (c q t : Nat) := toll (c^q) t

theorem last_bound (X : List α) {C : List β} {f : InkAt α β} {x : List α}
    {P R : List α → Prop} (v : Coloured C f) (hx : Fixed x P R f)
    (many : C.length^2<t) (wide : FreesiaScale.cost t*C.length^4<x.length) :
    KolkwitziaDual.Point X R 1 t 2 (lastCost C.length x.length t) (leading P f x) := by
  intro y hy
  have a := pointwise X (y:=y) v hx (by rw [hy]; exact many) (by rw [hy]; exact wide)
  rw [hy,←collect_one] at a
  rw [Nat.pow_one]
  exact Nat.mul_le_mul_left _ a

end Ternary.KolkwitziaCash
