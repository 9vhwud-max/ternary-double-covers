import Ternary.IberisPairRoot

/-! Lower tangent estimate for a positive power. -/
namespace Ternary.JasmineSeed
open Cycle Lift
set_option maxHeartbeats 18870000
set_option maxRecDepth 18876

variable {a b k r s j l : Nat}
theorem gain (y d k : Nat) :
    y^(k+1)+(k+1)*d*y^k ≤ (y+d)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := Nat.mul_le_mul_right y ih
    have p := Nat.mul_le_mul_left d (Nat.pow_le_pow_left (show y≤y+d by omega) (k+1))
    rw [Nat.pow_succ (y+d) (k+1), Nat.pow_succ y (k+1), Nat.pow_succ y k] at *
    grind

end Ternary.JasmineSeed
