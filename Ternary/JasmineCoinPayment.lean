import Ternary.JasminePowerForward

/-! The weight of a split between the endpoints. -/
namespace Ternary.JasmineCoin
open Cycle Lift
set_option maxHeartbeats 18910000
set_option maxRecDepth 18916

variable {a b k r s j l : Nat}
open JasmineSeed
open JasmineBase
open JasmineBlock
open JasminePower
def coin (r p q : Nat) := ((r+1)^2)^p*(r^2)^q

theorem lift (r p q : Nat) :
    coin r (1+p) q+coin r p (1+q)=expense r*coin r p q := by
  simp only [coin,expense,Nat.pow_add,Nat.pow_one]; grind

end Ternary.JasmineCoin
