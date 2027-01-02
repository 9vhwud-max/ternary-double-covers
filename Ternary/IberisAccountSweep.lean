import Ternary.IberisAccountIncrement

/-! Simultaneous induction for all the prices of an ordered row. -/
namespace Ternary.IberisAccount
open Cycle Lift
set_option maxHeartbeats 18620000
set_option maxRecDepth 18626

variable {Y l S z k D C K A D' C' K' A' : Nat}
open IberisRolling
theorem sweep {D C K A : Nat → Nat}
    (b : A 0=0) (r : 0<S)
    (p : ∀ k, Y*(2*C k+S*D k)≤2*l*A k+z)
    (u : ∀ k, (k+1)*D (k+1)+C k≤(k+1)*D k+C (k+1))
    (w : ∀ k, (k+1)*K (k+1)+A k=(k+1)*K k+A (k+1)) (k : Nat) :
    Y*S*D k≤l*S*K k+z := by
  have f : Bank Y l S z k (D k) (C k) (K k) (A k) := by
    induction k with
    | zero => rw [b]; exact start _ _ _ _ _ _ _
    | succ k ih => exact increment ih (pay ih (p k) r) (u k) (w k)
  exact pay f (p k) r

end Ternary.IberisAccount
