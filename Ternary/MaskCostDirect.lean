import Ternary.MaskCostCoupon

/-! Empty and nondecreasing faces need no drop test. -/
namespace Ternary.MaskCost
open Cycle Lift
set_option maxHeartbeats 8790000
set_option maxRecDepth 8796

open Marshjay
open Larkjay (put same)
variable {d : Nat}
open MaskGate (Rule Sub bot top compare)
open MaskFace (Watch)
theorem direct {h r : Bits d → Nat} (q : ∀ x, r x≤h x) (a : h bot=0) :
    2^d*h bot+area r≤2*area h := by
  have := Marshjay.mono _ _ q
  rw [a,Nat.mul_zero]
  omega

theorem spread {h r : Bits d → Nat} (a : ∀ x, h bot≤h x) (q : ∀ x, r x≤h x) :
    2^d*h bot+area r≤2*area h := by
  have t := Marshjay.mono _ _ a
  rw [Marshjay.const] at t
  have := Marshjay.mono _ _ q
  omega

end Ternary.MaskCost
