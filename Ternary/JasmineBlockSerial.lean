import Ternary.JasmineBlockUnit

/-! Pay for arbitrary exponents, including a final incomplete block. -/
namespace Ternary.JasmineBlock
open Cycle Lift
set_option maxHeartbeats 18890000
set_option maxRecDepth 18896

variable {a b k r s j l : Nat}
open JasmineSeed
open JasmineBase
theorem serial (a s k l : Nat) (h : 2*k≤a) (c : s≤l*k) :
    (a+1)^s ≤ 2^l*a^s := by
  induction l generalizing s with
  | zero => simp at c; simp [c]
  | succ l ih =>
    let t := min k s
    have f : s=s-t+t := by unfold t; omega
    have p := ih (s-t) (by rw [Nat.succ_mul] at c; unfold t; omega)
    have d := block a t (by unfold t; omega)
    conv => lhs; rw [f,Nat.pow_add]
    conv => rhs; rhs; rw [f,Nat.pow_add]
    rw [Nat.pow_succ, Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul p d

end Ternary.JasmineBlock
