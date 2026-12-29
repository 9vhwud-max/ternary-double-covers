import Ternary.CatbirdCost

/-! Joining the three letter requests and one new star shortfall. -/
namespace Ternary.Catbird
open Lower Chart
set_option maxHeartbeats 3470000
set_option maxRecDepth 4096

variable {a b c d e f g h k m n r t x y z : Nat}
theorem scale (k : Nat) (w : Antpitta.Ticket a g n) :
    (2^k*(g-a))*(2^k*(g-a)) ≤ 4^k*(9*(a*a))*n := by
  rw [Nat.mul_mul_mul_comm,←Nat.mul_pow,Nat.mul_assoc (4^k) (9*(a*a)) n]
  change 4^k*((g-a)*(g-a)) ≤ 4^k*(9*(a*a)*n)
  apply Nat.mul_le_mul_left
  rcases w with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.zero_mul]
    exact Nat.zero_le _
  exact Nat.le_trans (Antpitta.square (Nat.sub_le _ _)) h

def Budget (k a b r m n : Nat) :=
  demand k a b r m*demand k a b r m≤factor k a*n

theorem combine {l u v w : Nat}
    (p : x+y+z+t=2*m)
    (h₀ : Budget k a b r x l) (h₁ : Budget k a b r y u)
    (h₂ : Budget k a b r z v) (h₃ : Antpitta.Ticket a (2^r-t) w) :
    Budget (k+1) a b (r+1) m (l+u+v+w) := by
  unfold Budget at *
  rw [coeff]
  exact costs h₀ h₁ h₂ (scale k h₃) (step k a b r p)

theorem enough (p : 2^r+b≤m) (h : a≤b) : Budget 0 a b r m 0 := by
  unfold Budget
  rw [base h p,Nat.zero_mul]
  exact Nat.zero_le _

end Ternary.Catbird
