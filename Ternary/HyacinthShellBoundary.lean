import Ternary.HyacinthAtomJump

/-! Exact price of the moving degree. -/
namespace Ternary.HyacinthShell
open Cycle Lift
set_option maxHeartbeats 18290000
set_option maxRecDepth 18296

open Lower Chart
variable {q m d H Y Z : Nat}
open HyacinthScale
open HyacinthAtom
theorem boundary (p : Scale q m) (h : H+1≤m) :
    (H+1)*(H+2)*ticket q (H+1)=q*(H+1) := by
  rw [Nat.mul_assoc,recover p h,Nat.mul_comm]

end Ternary.HyacinthShell
