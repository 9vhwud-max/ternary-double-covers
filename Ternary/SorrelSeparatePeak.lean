import Ternary.SorrelSignedLeft

/-! The outer branch and global nonnegativity. -/
namespace Ternary.SorrelSeparate
open Cycle Lift
set_option maxHeartbeats 14400000
set_option maxRecDepth 14406

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelPanel (half halves)
variable {r t j : Nat} {z : Rat}
open SorrelColumn
open SorrelRange (path pass)
open SorrelSample (middle)
open SorrelSigned (cap capPos capLe)
theorem even (m : Nat) (p : 0≤z) : 0≤pass (96*m) (96*m) z := by
  rw [show 96*m=2*(48*m) by omega]
  exact SorrelRange.even p _ _

theorem highPeak (q : 1≤z) :
    0≤(z-1)*(4*z) ∧ (z-1)*(4*z)≤cap*z^4 := by
  have p : 0≤z := by grind
  constructor
  · exact Rat.mul_nonneg (by grind) (Rat.mul_nonneg (by decide) p)
  have h := Rat.mul_nonneg (square (2*z-3)) (show 0≤z+3 by grind)
  have t : 4*(z-1)≤cap*z^3 := by
    have eq : 5*cap=3 := by decide +kernel
    have a := Rat.pow_nonneg (n:=3) p
    apply Rat.le_of_mul_le_mul_left (c:=5) _ (by decide)
    rw [←Rat.mul_assoc 5 cap,eq]
    grind
  have v := Rat.mul_le_mul_of_nonneg_right t p
  grind

end Ternary.SorrelSeparate
