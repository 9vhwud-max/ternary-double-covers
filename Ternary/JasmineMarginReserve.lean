import Ternary.JasmineRoundingWidth

/-! There is room for rounding both parameters at once. -/
namespace Ternary.JasmineMargin
open Cycle Lift
set_option maxHeartbeats 19260000
set_option maxRecDepth 19266

variable {q n j c r D : Nat}
open JasmineRounding
theorem room (p : 0<j) (w : 2≤q) (h : (12*q)^2*j≤n) :
    24*q*j+12*q≤n := by
  have a := Nat.mul_le_mul_left q p
  have b := Nat.mul_le_mul_left (q*j) w
  rw [Nat.pow_two] at h
  have k : q≤q*j := by omega
  grind

end Ternary.JasmineMargin
