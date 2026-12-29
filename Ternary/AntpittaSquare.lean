import Ternary.SeaparrotLift

/-! The small-budget case of a quadratic stopping argument. -/
namespace Ternary.Antpitta
open Lower Chart
set_option maxHeartbeats 3450000
set_option maxRecDepth 4096

variable {a b c d e f g h k m n r t x y z : Nat}
/-- A terminal in the specified band is counted only once. -/
def Ticket (a g n : Nat) := g≤a ∨ g*g≤9*(a*a)*n

theorem square (l : x≤y) : x*x≤y*y := Nat.mul_le_mul l l

theorem order (l : x*x≤y*y) : x≤y := Nat.mul_self_le_mul_self_iff.mp l

theorem amgm (x y : Nat) : 2*(x*y) ≤ x*x+y*y := by
  rcases Nat.le_total x y with hs|hs
  · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hs
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm]
    omega
  · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hs
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm]
    omega

theorem one (t : Ticket a g n) (hn : n≤1) : g≤a+2*a*n := by
  rcases t with h|h
  · omega
  rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
  · simp only [Nat.mul_zero] at h
    have := order (x:=g) (y:=0) h
    omega
  · simp only [Nat.mul_one] at *
    have : g*g≤(3*a)*(3*a) := by rw [Nat.mul_mul_mul_comm]; exact h
    have := order this
    omega

end Ternary.Antpitta
