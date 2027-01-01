import Ternary.SorrelSeparatePeak

/-! A positive fourth-power tilt above one. -/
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
theorem high (m : Nat) (q : 1≤z) :
    pass (96*m) (96*m) z ≤ cap^(96*m)*(z^4)^(96*m) := by
  have a : (1-z)^(96*m)=(z-1)^(96*m) := by
    rw [show 1-z= -(z-1) by grind,show 96*m=2*(48*m) by omega,negEven]
  have u := Rat.le_trans (by decide +kernel : half≤1) q
  have v := Rat.mul_le_mul_of_nonneg_left (middle u (96*m))
    (Rat.pow_nonneg (n:=96*m) (show 0≤z-1 by grind))
  rw [←mulP] at v
  unfold pass
  rw [a,←mulP]
  exact Rat.le_trans v (powerLe (highPeak q).1 (highPeak q).2 _)

end Ternary.SorrelSeparate
