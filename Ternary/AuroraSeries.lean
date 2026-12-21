import Ternary.AuroraTable

namespace Ternary.Aurora
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot Cascade RG Carrier
open scoped Classical
set_option maxHeartbeats 4000000

def alternator (a _ : Nat) := 5 + a%2

private def slope (u v a _ : Nat) := u + v*(a%2)

private theorem turn (u v : Nat) :
    contract (slope u v) = slope (1024*u + 243*v) (538*v) := by
  funext a b
  simp [contract,walk4,step4,slope]
  rcases (show a%2=0 ∨ a%2=1 by omega) with h|h
  · rw [h,show (1+a)%2=1 by omega];simp;omega
  rw [h,show (1+a)%2=0 by omega];simp;omega

private theorem telescope (r u v : Nat) :
    2*billOf r (slope u v) + 538^r*v = 1024^r*(2*u+v) := by
  induction r generalizing u v with
  | zero => simp [billOf,slope]
  | succ r ih =>
    rw [billOf,turn,Nat.pow_succ,Nat.mul_assoc (538^r),ih,Nat.pow_succ,Nat.mul_assoc (1024^r)]
    exact congrArg ((1024^r)*·) (by omega)

theorem closed (r : Nat) :
    2*billOf r alternator + 538^r = 11*1024^r := by
  have e : alternator = slope 5 1 := by funext a b;simp [alternator,slope]
  rw [e, Nat.mul_comm 11]
  simpa only [Nat.mul_one] using telescope r 5 1

end Ternary.Aurora
