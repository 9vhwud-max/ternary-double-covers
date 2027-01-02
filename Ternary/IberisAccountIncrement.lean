import Ternary.IberisRollingPay

/-! Reinvest the sharper prefix estimate into the next price level. -/
namespace Ternary.IberisAccount
open Cycle Lift
set_option maxHeartbeats 18620000
set_option maxRecDepth 18626

variable {Y l S z k D C K A D' C' K' A' : Nat}
open IberisRolling
theorem increment (p : Bank Y l S z k D C K A)
    (e : Y*S*D≤l*S*K+z)
    (d : (k+1)*D'+C≤(k+1)*D+C')
    (c : (k+1)*K'+A=(k+1)*K+A') : Bank Y l S z (k+1) D' C' K' A' := by
  have i := Nat.mul_le_mul_left (Y*S) d
  have u := congrArg (l*S*·) c
  unfold Bank at *
  grind

end Ternary.IberisAccount
