import Ternary.JasmineMarginReserve

/-! The proportional test fits inside the desired deviation. -/
namespace Ternary.JasmineMargin
open Cycle Lift
set_option maxHeartbeats 19260000
set_option maxRecDepth 19266

variable {q n j c r D : Nat}
open JasmineRounding
theorem margin (p : 0<j) (w : 2≤q) (h : (12*q)^2*j≤n)
    (a : 12*q*j*r≤n+12*q*j) (b : 3*n≤4*q*c) (z : 4*q*c≤3*n+4*q) :
    q*(r*(j+j)+c)≤n ∧ n+(r*(j+j)+c)≤2*(q*c) := by
  have y := room p w h
  have f : q*(r*(j+j)+c)≤n := by grind
  have k := Nat.mul_le_mul_right (r*(j+j)+c) w
  grind

end Ternary.JasmineMargin
