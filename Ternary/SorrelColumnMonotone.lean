import Ternary.SorrelIdentityTransfer

/-! Comparisons for powers of factors below one. -/
namespace Ternary.SorrelColumn
open Cycle Lift
set_option maxHeartbeats 14350000
set_option maxRecDepth 14356

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelPanel (half halves)
variable {r t j : Nat} {z : Rat}
theorem pSmall (h : 0≤a) (u : a≤1) (n : Nat) : a^n≤1 := by
  simpa only [oneP] using powerLe h u n

theorem pDown (h : 0≤a) (u : a≤1) (k : m≤n) : a^n≤a^m := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le k
  rw [pAdd]
  simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left
    (pSmall h u j) (Rat.pow_nonneg (n:=m) h)

theorem pEven (n : Nat) (x : Rat) : 0≤x^(2*n) := by
  rw [pMul]
  exact Rat.pow_nonneg (square _)

theorem negEven (n : Nat) (x : Rat) : (-x)^(2*n)=x^(2*n) := by
  rw [pMul,pMul,show (-x)^2=x^2 by grind]

end Ternary.SorrelColumn
