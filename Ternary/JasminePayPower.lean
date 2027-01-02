import Ternary.JasmineDriftStep

/-! A tangent inequality with no denominator. -/
namespace Ternary.JasminePay
open Cycle Lift
set_option maxHeartbeats 19040000
set_option maxRecDepth 19046

variable {Y S K P q h H X a b : Nat}
open JasmineDrift
theorem power (t : 1≤q) (e : a≤q*h*b) :
    (h+1)*a^q≤h*(a+b)^q := by
  cases q with
  | zero => omega
  | succ k =>
    have z := Nat.mul_le_mul_left h (JasmineSeed.gain a b k)
    have y := Nat.mul_le_mul_left (a^k) e
    simp only [Nat.pow_succ] at *
    grind

end Ternary.JasminePay
