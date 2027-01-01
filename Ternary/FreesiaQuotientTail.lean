import Ternary.FreesiaQuotientRow

/-! Cancel the input normalizer after raising the first moment. -/
namespace Ternary.FreesiaQuotient
open Cycle Lift
set_option maxHeartbeats 17300000
set_option maxRecDepth 17306

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaScale FreesiaDraw FreesiaPaint FreesiaTable FreesiaVector FreesiaMatched FreesiaCount
open FreesiaRank
open FreesiaTail
open FreesiaMix
theorem remove_tail {A B F T U V : Nat} (ha : 0<A)
    (w : A*U^q ≤ A^q*V) (h : T*V^n ≤ (B*A)^n*F) :
    T*U^(q*n) ≤ (A^q*B)^n*F := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<A^n from Nat.pow_pos ha)
  rw [Nat.pow_mul]
  exact calc
    _ = T*(A*U^q)^n := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ T*(A^q*V)^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w n)
    _ = (A^q)^n*(T*V^n) := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ (A^q)^n*((B*A)^n*F) := Nat.mul_le_mul_left _ h
    _ = _ := by simp only [Nat.mul_pow]; ac_rfl

end Ternary.FreesiaQuotient
