import Ternary.JasmineSeedGain

/-! Upper tangent estimate for a positive power. -/
namespace Ternary.JasmineSeed
open Cycle Lift
set_option maxHeartbeats 18870000
set_option maxRecDepth 18876

variable {a b k r s j l : Nat}
theorem cost (y d k : Nat) :
    (y+d)^(k+1) ≤ y^(k+1)+(k+1)*d*(y+d)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := Nat.mul_le_mul_right y ih
    have c := Nat.mul_le_mul_left ((k+1)*d) (Nat.mul_le_mul_left ((y+d)^k)
      (show y≤y+d by omega))
    simp only [Nat.pow_succ] at *
    grind

end Ternary.JasmineSeed
