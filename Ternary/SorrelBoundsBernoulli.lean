import Ternary.SorrelDecayBudget

/-! Two elementary power inequalities. -/
namespace Ternary.SorrelBounds
open Cycle Lift
set_option maxHeartbeats 14510000
set_option maxRecDepth 14516

variable {a b c d x Y X : Rat} {m n j r t : Nat}
open SorrelOrder
open SorrelColumn
open SorrelScalar (Bound)
open SorrelPanel (half halves)
open SorrelSigned (cap capPos capLe)
open SorrelSupply (bulk tar bud)
open SorrelMetrics (Fit)
theorem lower (h : 1≤a) (n : Nat) :
    1+(n:Rat)*(a-1)≤a^n := by
  induction n with
  | zero => rw [Rat.pow_zero]; simp; decide +kernel
  | succ n ih =>
    rw [Rat.pow_succ,Rat.natCast_add]
    have p := Rat.mul_le_mul_of_nonneg_right ih (show 0≤a by grind)
    have q := Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) (square (a-1))
    have u : ((1:Nat):Rat)=1 := rfl
    grind

theorem upper (h : 1≤a) (n : Nat) :
    a^n*(1-(n:Rat)*(a-1))≤1 := by
  induction n with
  | zero => rw [Rat.pow_zero]; simp; decide +kernel
  | succ n ih =>
    rw [Rat.pow_succ,Rat.natCast_add]
    have q := Rat.mul_nonneg (Rat.pow_nonneg (n:=n) (show 0≤a by grind))
      (Rat.mul_nonneg (Rat.natCast_nonneg (a:=n+1)) (square (a-1)))
    rw [Rat.natCast_add] at q
    have u : ((1:Nat):Rat)=1 := rfl
    grind

end Ternary.SorrelBounds
