import Ternary.FreesiaQuotientTail

/-! Only the tail palette expands in the induction. -/
namespace Ternary.FreesiaPower
open Cycle Lift
set_option maxHeartbeats 17310000
set_option maxRecDepth 17316

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaScale FreesiaDraw FreesiaPaint FreesiaTable FreesiaVector FreesiaMatched FreesiaCount
open FreesiaRank
open FreesiaTail
open FreesiaMix
open FreesiaQuotient
theorem raise_row {X : List α} (hX : 0<X.length) (ih : Estimate X k (List β)) :
    Estimate X (k+1) β := by
  intro P C f v
  let q := width k C.length
  have many : C.length^(2*k)<q := Nat.lt_succ_self _
  have h := mixed ih P C v many
  have e := remove_row (Nat.pow_pos hX) h (charges_sum X k q P f)
    (show factor (k+1) C.length=FreesiaScale.cost q * loss k C.length q from rfl)
  have a := remove_tail (Nat.pow_pos hX) (draw_bound X P k (Nat.succ_pos _)) e
  rw [Nat.mul_succ,Nat.pow_add,Nat.pow_succ X.length k,rank,Nat.pow_mul (X.length^k * X.length),
    Nat.mul_pow]
  exact a

end Ternary.FreesiaPower
