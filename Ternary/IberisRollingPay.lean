import Ternary.IberisRollingSavings

/-! Combine the potential with the price constraint at its moving boundary. -/
namespace Ternary.IberisRolling
open Cycle Lift
set_option maxHeartbeats 18610000
set_option maxRecDepth 18616

variable {Y l S z k D C K A D' C' K' A' : Nat}
theorem pay (p : Bank Y l S z k D C K A)
    (e : Y*(2*C+S*D)≤2*l*A+z) (r : 0<S) :
    Y*S*D≤l*S*K+z := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<2*k+S by omega)
  have w := Nat.mul_le_mul_left S e
  have u : 0≤l*S*S*K := Nat.zero_le _
  unfold Bank at p
  grind

end Ternary.IberisRolling
