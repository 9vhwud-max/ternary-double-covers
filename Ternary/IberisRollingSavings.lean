import Ternary.IberisAmountCurve

/-! A potential for the two cumulative savings. -/
namespace Ternary.IberisRolling
open Cycle Lift
set_option maxHeartbeats 18610000
set_option maxRecDepth 18616

variable {Y l S z k D C K A D' C' K' A' : Nat}
def Bank (Y l S z k D C K A : Nat) :=
  Y*S*k*D+l*S*A ≤ Y*S*C+l*S*k*K+k*z

theorem start (Y l S z D C K : Nat) : Bank Y l S z 0 D C K 0 := by
  simp [Bank]

end Ternary.IberisRolling
