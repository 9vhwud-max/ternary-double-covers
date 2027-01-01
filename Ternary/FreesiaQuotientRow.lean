import Ternary.FreesiaMixAverage

/-! Cancel the mass of the sampled leading word. -/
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
theorem remove_row {A B E F G H S T V Z : Nat} (hb : 0<B)
    (h : B*T*V^n ≤ (B*A)^n*(H*S)) (z : E*S=Z*B*G) (f : F=Z*H) :
    T*E*V^n ≤ (B*A)^n*(F*G) := by
  apply Nat.le_of_mul_le_mul_left _ hb
  exact calc
    _ = E*(B*T*V^n) := by ac_rfl
    _ ≤ E*((B*A)^n*(H*S)) := Nat.mul_le_mul_left E h
    _ = (B*A)^n*(H*(E*S)) := by ac_rfl
    _ = _ := by rw [z,f]; ac_rfl

end Ternary.FreesiaQuotient
