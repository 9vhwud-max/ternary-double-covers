import Ternary.SorrelSampleEnvelope

/-! The decreasing part of the binary parabola. -/
namespace Ternary.SorrelSigned
open Cycle Lift
set_option maxHeartbeats 14390000
set_option maxRecDepth 14396

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelPanel (half halves)
variable {r t j : Nat} {z : Rat}
open SorrelColumn
open SorrelRange (path pass)
open SorrelSample (middle)
def cap : Rat := 3/5
theorem capPos : 0≤cap := by decide +kernel
theorem capLe : cap≤1 := by decide +kernel

theorem peak (h : cap≤z) (u : z≤1) :
    0≤(1-z)*(4*z) ∧ (1-z)*(4*z)≤24/25 := by
  have p := Rat.le_trans capPos h
  constructor
  · exact Rat.mul_nonneg (by grind) (Rat.mul_nonneg (by decide) p)
  have t : 1≤cap+cap := by decide +kernel
  have r := Rat.mul_nonneg (show 0≤z-cap by grind)
    (show 0≤z+cap-1 by grind)
  have k : (1-cap)*(4*cap)=24/25 := by decide +kernel
  grind

theorem power (m : Nat) : ((24:Rat)/25)^(96*m)≤cap^m := by
  rw [pMul]
  apply powerLe (Rat.pow_nonneg (by decide +kernel))
  exact Rat.le_trans (pDown (by decide +kernel : (0:Rat)≤24/25)
    (by decide +kernel) (by decide : 16≤96)) (by decide +kernel)

end Ternary.SorrelSigned
