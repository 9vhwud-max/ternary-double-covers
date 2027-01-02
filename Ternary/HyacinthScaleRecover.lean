import Ternary.HyacinthScaleCommon

/-! Exact integer reciprocal weight at every allowed degree. -/
namespace Ternary.HyacinthScale
open Cycle Lift
set_option maxHeartbeats 18270000
set_option maxRecDepth 18276

open Lower Chart
variable {q m d H Y Z : Nat}
def ticket (q d : Nat) := q/(d+1)

theorem recover (p : Scale q m) (h : d≤m) : (d+1)*ticket q d=q :=
  Nat.mul_div_cancel' (p.2 _ h)

theorem positive (p : Scale q m) (h : d≤m) : 0<ticket q d := by
  have z := recover p h
  have u := p.1
  apply Nat.lt_of_not_le
  intro k
  rw [show ticket q d=0 by omega,Nat.mul_zero] at z
  omega

end Ternary.HyacinthScale
