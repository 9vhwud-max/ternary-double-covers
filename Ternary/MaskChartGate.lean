import Ternary.MaskChartBudget

/-! Saturation discharges the persistent-drop requirement. -/
namespace Ternary.MaskChart
open Cycle Lift
set_option maxHeartbeats 8810000
set_option maxRecDepth 8816

open Marshjay
open Larkjay (put same)
variable {d : Nat}
open MaskGate (Rule Sub bot top compare)
open MaskFace (Watch)
open MaskAim (Mild Steady)
theorem gate {K : Nat} {h f : Bits d → Nat} (k : 0<K) (a : Budget K h f)
    (p : Steady f) : Rule h := by
  refine ⟨cap k a,lock k a p,?_⟩
  intro x y i e j t b c
  have m := a x
  have n := a (put x i true)
  rw [b,Nat.mul_one] at m
  rw [c,Nat.mul_zero] at n
  have l := (p x y i e j t).2 (by omega)
  have u := a y
  have v := a (put y i true)
  by_cases r : h y=0
  · rw [r,Nat.mul_zero] at u
    omega
  exact Nat.pos_of_ne_zero r

end Ternary.MaskChart
