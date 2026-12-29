import Ternary.AntpittaSquare

/-! Four children pay for the square of a large shortage. -/
namespace Ternary.Antpitta
open Lower Chart
set_option maxHeartbeats 3450000
set_option maxRecDepth 4096

variable {a b c d e f g h k m n r t x y z : Nat}
theorem terminal (a g : Nat) (h : g≤2*a) : Ticket a g 1 := by
  right
  have := square h
  rw [Nat.mul_mul_mul_comm 2 a 2 a] at this
  simp only [Nat.mul_one]
  omega

theorem tangent (t : Ticket a x n) (h : 4*a≤g) :
    4*(g*x) ≤ g*g + 4*(9*(a*a)*n) := by
  rcases t with s|s
  · have y := Nat.mul_le_mul_left g (show 4*x≤g by omega)
    rw [Nat.mul_left_comm g 4 x] at y
    omega
  have y := amgm g (2*x)
  rw [Nat.mul_left_comm g 2 x,Nat.mul_mul_mul_comm 2 x 2 x] at y
  omega

theorem cascade {l : Nat} (wa : Ticket a b k) (wb : Ticket a c l)
    (wc : Ticket a d m) (wd : Ticket a e n) (t : 2*g≤b+c+d+e) (hot : 2*a<g) :
    Ticket a g (k+l+m+n) := by
  by_cases f : k+l+m+n≤1
  · have := one wa (by omega)
    have := one wb (by omega)
    have := one wc (by omega)
    have := one wd (by omega)
    have y := Nat.mul_le_mul_left (2*a) f
    simp only [Nat.mul_add,Nat.mul_one] at y
    by_cases z : k+l+m+n=0
    · simp only [show k=0 by omega,show l=0 by omega,show m=0 by omega,show n=0 by omega,
        Nat.mul_zero] at *
      omega
    right
    have r := square (show g≤3*a by omega)
    rw [Nat.mul_mul_mul_comm 3 a 3 a] at r
    rw [show k+l+m+n=1 by omega,Nat.mul_one]
    exact r
  right
  by_cases h : g≤4*a
  · have r := square h
    rw [Nat.mul_mul_mul_comm 4 a 4 a] at r
    have y := Nat.mul_le_mul_left (9*(a*a)) (show 2≤k+l+m+n by omega)
    omega
  have j : 4*a≤g := by omega
  have := tangent wa j
  have := tangent wb j
  have := tangent wc j
  have := tangent wd j
  have y := Nat.mul_le_mul_left g t
  rw [Nat.mul_left_comm g 2 g] at y
  simp only [Nat.mul_add] at y ⊢
  omega

end Ternary.Antpitta
