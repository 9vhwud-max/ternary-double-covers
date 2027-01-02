import Ternary.JasmineBaseBudget

/-! A single squared block costs at most two. -/
namespace Ternary.JasmineBlock
open Cycle Lift
set_option maxHeartbeats 18890000
set_option maxRecDepth 18896

variable {a b k r s j l : Nat}
open JasmineSeed
open JasmineBase
theorem block (a k : Nat) (h : 2*k≤a) : (a+1)^k ≤ 2*a^k := by
  cases k with
  | zero => simp
  | succ k =>
    have p := cost a 1 k
    have e := Nat.mul_le_mul_right ((a+1)^k)
      (show 2*(k+1)≤a+1 by omega)
    rw [Nat.pow_succ (a+1) k] at p ⊢
    rw [Nat.mul_one] at p
    rw [Nat.mul_assoc] at e
    rw [Nat.mul_comm _ (a+1)] at p ⊢
    omega

end Ternary.JasmineBlock
