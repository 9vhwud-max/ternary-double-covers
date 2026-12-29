import Ternary.HawkfinchLine

/-! Weighted Cauchy without real square roots. -/
namespace Ternary.Catbird
open Lower Chart
set_option maxHeartbeats 3470000
set_option maxRecDepth 4096

variable {a b c d e f g h k m n r t x y z : Nat}
/-- Weighted Cauchy inequality, without division or square roots. -/
theorem cross (u : x*x≤a*m) (v : y*y≤b*n) :
    2*(x*y)≤a*n+b*m := by
  have t : (x*y)*(x*y)≤(a*n)*(b*m) := by
    rw [Nat.mul_mul_mul_comm x y x y,Nat.mul_mul_mul_comm a n b m,Nat.mul_comm n m,
      ←Nat.mul_mul_mul_comm a m b n]
    exact Nat.mul_le_mul u v
  apply Antpitta.order
  rw [Nat.mul_mul_mul_comm 2 (x*y) 2 (x*y)]
  have := Nat.mul_le_mul_left 4 t
  have := Antpitta.amgm (a*n) (b*m)
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm (b*m) (a*n)]
  omega

theorem pair (u : x*x≤a*m) (v : y*y≤b*n) :
    (x+y)*(x+y)≤(a+b)*(m+n) := by
  have := cross u v
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm y x,Nat.add_mul,Nat.mul_add,Nat.mul_add]
  omega

theorem costs {l : Nat} (u : b*b≤x*k) (v : c*c≤x*l)
    (w : d*d≤x*m) (z : e*e≤y*n) (h : g≤b+c+d+e) :
    g*g≤(3*x+y)*(k+l+m+n) := by
  rw [show 3*x=x+x+x by omega]
  exact Nat.le_trans (Antpitta.square h) (pair (pair (pair u v) w) z)

end Ternary.Catbird
