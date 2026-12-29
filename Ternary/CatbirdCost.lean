import Ternary.CatbirdCauchy

/-! Scale-dependent requests at the three letter children. -/
namespace Ternary.Catbird
open Lower Chart
set_option maxHeartbeats 3470000
set_option maxRecDepth 4096

variable {a b c d e f g h k m n r t x y z : Nat}
/-- The scale k stops at the all-letter floor 2^r+b.
The argument r here is the current dimension. -/
def demand (k a b r m : Nat) :=
  3^k*(b-a)+2^k*(a+2^r)-2^k*m

def factor (k a : Nat) := (4^k-3^k)*(9*(a*a))

theorem base (l : a≤b) (h : 2^r+b≤m) : demand 0 a b r m=0 := by
  simp only [demand,Nat.pow_zero,Nat.one_mul]
  omega

theorem coeff (k a : Nat) : factor (k+1) a=3*factor k a+4^k*(9*(a*a)) := by
  have p := Nat.pow_le_pow_left (show 3≤4 by decide) k
  have u : 4^(k+1)-3^(k+1)=3*(4^k-3^k)+4^k := by
    rw [Nat.pow_succ,Nat.pow_succ]
    omega
  unfold factor
  rw [u,Nat.add_mul,Nat.mul_assoc]

theorem step (k a b r : Nat) (p : x+y+z+t=2*m) :
    demand (k+1) a b (r+1) m ≤
      demand k a b r x+demand k a b r y+demand k a b r z+2^k*(2^r-t-a) := by
  have l := congrArg (fun w => 2^k*w) p
  have q := Nat.mul_le_mul_left (2^k) (show 2^r≤2^r-t-a+t+a by omega)
  simp only [demand,Nat.pow_succ,Nat.mul_add,Nat.mul_assoc] at l q ⊢
  rw [Nat.mul_left_comm (2^k) 2 m] at l
  rw [Nat.mul_left_comm (3^k) 3 (b-a),Nat.mul_left_comm (2^k) 2 a,
    Nat.mul_left_comm (2^k) 2 (2^r*2),←Nat.mul_assoc (2^k) (2^r) 2,Nat.mul_left_comm (2^k) 2 m]
  omega

end Ternary.Catbird
