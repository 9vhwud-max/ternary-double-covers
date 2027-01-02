import Ternary.KolkwitziaDualCancel

/-! Restore a row with the selected moment exponent and the exact pair count. -/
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

theorem lift_row {X : List α} {P : List α → Prop} {F : Nat} {g : List (List α) → Nat}
    (hX : 0<X.length) (hq : 0<q) (hn : 0<n) (h : KolkwitziaDual.Point X P k q n F g) :
    X.length^(2*(k+1))*amount X (k+1) P^(q*n) ≤
    (X.length^(k+1))^(q*n) * (FreesiaScale.cost q*F*payout X (k+1) g) := by
  have e := FreesiaQuotient.remove_tail (Nat.pow_pos hX) (draw_bound X P k hq)
    (KolkwitziaDual.cancel hX hn h)
  rw [Nat.mul_succ,Nat.pow_add,Nat.pow_succ X.length k,Nat.pow_mul (X.length^k * X.length),
    Nat.mul_pow]
  exact e

end Ternary.KolkwitziaCash
