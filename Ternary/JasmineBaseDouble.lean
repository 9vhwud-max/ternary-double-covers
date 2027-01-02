import Ternary.JasmineSeedCost

/-! The ratio of the two endpoint weights over one block. -/
namespace Ternary.JasmineBase
open Cycle Lift
set_option maxHeartbeats 18880000
set_option maxRecDepth 18886

variable {a b k r s j l : Nat}
open JasmineSeed
theorem twice (h : 0<r) : 2*r^r≤(r+1)^r := by
  cases r with
  | zero => omega
  | succ k =>
    have t := gain (k+1) 1 k
    rw [Nat.pow_succ (k+1) k] at t ⊢
    rw [Nat.mul_one,Nat.mul_comm (k+1)] at t
    omega

end Ternary.JasmineBase
