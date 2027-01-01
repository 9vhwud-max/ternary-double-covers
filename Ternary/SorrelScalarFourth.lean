import Ternary.SorrelScalarSigned

/-! Even-power tests and the two-channel estimate. -/
namespace Ternary.SorrelScalar
open Cycle Lift
set_option maxHeartbeats 13720000
set_option maxRecDepth 13726

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
theorem Bound.power (h : Bound a b) (n : Nat) : Bound (a^n) (b^n) := by
  induction n with
  | zero => rw [Rat.pow_zero,Rat.pow_zero]; exact nonneg (by decide)
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact ih.mul h

theorem Bound.sq (h : Bound a b) : a^2≤b^2 := (h.power 2).2

theorem Bound.fromSq (q : 0≤b) (h : a^2≤b^2) : Bound a b := by
  rcases Rat.nonneg_total a with s|s
  · exact (Bound.nonneg s).weaken (toPower s h q)
  · rw [show a^2=(-a)^2 by grind] at h
    simpa only [Rat.neg_neg] using ((Bound.nonneg s).weaken (toPower s h q)).neg

theorem Bound.fromFourth (q : 0≤b) (h : a^4≤b^4) : Bound a b := by
  rw [show a^4=(a^2)^2 by grind,show b^4=(b^2)^2 by grind] at h
  exact fromSq q (toPower (square a) h (square b))

theorem squareDiff (x y : Rat) : (x+y)^2≤2*x^2+2*y^2 := by
  have h := square (x-y)
  rw [show 2*x^2+2*y^2=(x+y)^2+(x-y)^2 by grind]
  simpa only [Rat.add_zero] using Rat.add_le_add_left (c:=(x+y)^2) |>.mpr h

end Ternary.SorrelScalar
