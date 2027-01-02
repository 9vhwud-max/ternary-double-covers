import Ternary.JasmineReleaseFlow

/-! Force a quantitative tail at any selected cap. -/
namespace Ternary.JasmineRelease
open Cycle Lift
set_option maxHeartbeats 19050000
set_option maxRecDepth 19056

variable {Y S K P q h H X a b : Nat}
open JasmineDrift
open JasminePay
theorem tail {C V : Nat → Nat} (t : 1≤q) (w : 1≤H)
    (e : ∀ h, Y*C h≤q*Y*h*V h+h*S)
    (p : ∀ h, C (h+1)=C h+V h) :
    H*(yieldAt q Y S (C 1))^q ≤ (q*H*yieldAt q Y S (V H))^q := by
  have z := flow t w e p
  rw [show fund q Y S 1 (C 1)=yieldAt q Y S (C 1) by simp [fund,yieldAt]] at z
  exact Nat.le_trans z (Nat.pow_le_pow_left (paid t (e H)) _)

end Ternary.JasmineRelease
