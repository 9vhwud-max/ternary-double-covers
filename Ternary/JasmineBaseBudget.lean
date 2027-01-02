import Ternary.JasmineBaseDouble

/-! The cost of a block of squared biases. -/
namespace Ternary.JasmineBase
open Cycle Lift
set_option maxHeartbeats 18880000
set_option maxRecDepth 18886

variable {a b k r s j l : Nat}
open JasmineSeed
def credit (r : Nat) := 2*(r+1)*r
def expense (r : Nat) := (r+1)^2+r^2

theorem budget (r : Nat) : expense r=credit r+1 ∧ 2*r^2≤credit r := by
  unfold credit expense
  grind

end Ternary.JasmineBase
