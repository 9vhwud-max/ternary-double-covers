import Ternary.SorrelRangePascal

/-! Sign control even beyond the unit interval. -/
namespace Ternary.SorrelRange
open Cycle Lift
set_option maxHeartbeats 14360000
set_option maxRecDepth 14366

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelPanel (half halves)
variable {r t j : Nat} {z : Rat}
open SorrelColumn
theorem pathPos (p : 0≤z) (r t : Nat) : 0≤path r t z := by
  induction r generalizing t with
  | zero => rw [path]; decide
  | succ r ih =>
    induction t with
    | zero => rw [path]; exact Rat.le_refl
    | succ t sh =>
      rw [path]
      exact Rat.add_nonneg (ih (t+1)) (Rat.mul_nonneg p sh)

theorem even (p : 0≤z) (r t : Nat) : 0≤pass (2*r) t z :=
  Rat.mul_nonneg (pEven _ _) (pathPos p _ _)

theorem unit (p : 0≤z) (q : z≤1) (r t : Nat) : 0≤pass r t z :=
  Rat.mul_nonneg (Rat.pow_nonneg ((Rat.le_iff_sub_nonneg _ _).mp q)) (pathPos p _ _)

end Ternary.SorrelRange
