import Ternary.MaskFaceCrossing

/-! A persistent drop pays the Boolean low price and a reserve. -/
namespace Ternary.MaskCost
open Cycle Lift
set_option maxHeartbeats 8790000
set_option maxRecDepth 8796

open Marshjay
open Larkjay (put same)
variable {d : Nat}
open MaskGate (Rule Sub bot top compare)
open MaskFace (Watch)
theorem coupon {h r : Bits d → Nat} (p : Rule h) (q : Watch h r) :
    2^d*h bot+area r≤2*area h := by
  induction d with
  | zero =>
    have := q.pay bot
    change 2^0*h bot+r bot≤2*h bot
    simp only [Nat.pow_zero,Nat.one_mul]
    omega
  | succ d ih =>
    by_cases a : h (grow true bot)<h (grow false bot)
    · obtain ⟨m,l,z⟩ := MaskFace.crossing p q a
      have w := Marshjay.mono _ _ (fun x : Bits d => q.pay (grow true x))
      rw [m,Nat.mul_one,Nat.pow_succ,area,area]
      omega
    have c := ih (MaskGate.cut_rule p false) (MaskFace.cut_watch q false)
    have b := ih (MaskGate.cut_rule p true) (MaskFace.cut_watch q true)
    rw [MaskFace.base] at a c
    have w := Nat.mul_le_mul_left (2^d) (Nat.le_of_not_gt a)
    rw [Nat.pow_succ,Nat.mul_comm (2^d) 2,Nat.mul_assoc,area,area]
    omega

end Ternary.MaskCost
