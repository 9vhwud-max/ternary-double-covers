import Ternary.SorrelSampleOrigin

/-! Controlling the Pascal array near and beyond one. -/
namespace Ternary.SorrelSample
open Cycle Lift
set_option maxHeartbeats 14380000
set_option maxRecDepth 14386

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelPanel (half halves)
variable {r t j : Nat} {z : Rat}
open SorrelColumn
open SorrelRange (path pass)
theorem envelope (p : half≤z) (r t : Nat) :
    path r t z ≤ 2^r*(2^t*z^t) := by
  have u := Rat.le_trans SorrelPanel.positive p
  induction r generalizing t with
  | zero =>
    rw [path,Rat.pow_zero,Rat.one_mul,←mulP]
    exact pOne (by have v := halves; grind) _
  | succ r ih =>
    induction t with
    | zero =>
      rw [path]
      exact Rat.mul_nonneg (Rat.pow_nonneg (by decide))
        (Rat.mul_nonneg (Rat.pow_nonneg (by decide)) (Rat.pow_nonneg u))
    | succ t sh =>
      have l := ih (t+1)
      have a := Rat.mul_le_mul_of_nonneg_left sh u
      rw [Rat.pow_succ (2:Rat) t,Rat.pow_succ z] at l
      rw [Rat.pow_succ (2:Rat) r] at a
      rw [path,Rat.pow_succ (2:Rat) t,Rat.pow_succ z,Rat.pow_succ (2:Rat) r]
      grind

theorem middle (p : half≤z) (r : Nat) :
    path r r z≤(4*z)^r := by
  rw [show (4:Rat)=2*2 by decide +kernel,mulP,mulP,Rat.mul_assoc]
  exact envelope p r r

end Ternary.SorrelSample
