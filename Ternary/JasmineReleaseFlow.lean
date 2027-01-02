import Ternary.JasminePayInduct

/-! Growth of a truncated count with a proportional error term. -/
namespace Ternary.JasmineRelease
open Cycle Lift
set_option maxHeartbeats 19050000
set_option maxRecDepth 19056

variable {Y S K P q h H X a b : Nat}
open JasmineDrift
open JasminePay
theorem flow {C V : Nat → Nat} (t : 1≤q) (w : 1≤H)
    (e : ∀ h, Y*C h≤q*Y*h*V h+h*S)
    (p : ∀ h, C (h+1)=C h+V h) :
    H*(fund q Y S 1 (C 1))^q ≤ (fund q Y S H (C H))^q := by
  apply progress (J:=fun h => fund q Y S h (C h))
    (F:=fun h => yieldAt q Y S (V h)) t (fun h => paid t (e h)) _ w
  intro h
  rw [p]
  exact step _ _ _ _ _ _

end Ternary.JasmineRelease
