import Ternary.JasminePowerRaise

/-! Amplify a displacement between the two endpoint counts. -/
namespace Ternary.JasminePower
open Cycle Lift
set_option maxHeartbeats 18900000
set_option maxRecDepth 18906

variable {a b k r s j l : Nat}
open JasmineSeed
open JasmineBase
open JasmineBlock
theorem forward (h : 0<r) (b : r*k≤s) :
    2^k*r^s ≤ (r+1)^s := by
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le b
  rw [e,Nat.pow_add,Nat.pow_add, Nat.pow_mul,Nat.pow_mul,←Nat.mul_assoc,←Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (twice h) _)
    (Nat.pow_le_pow_left (by omega) _)

end Ternary.JasminePower
