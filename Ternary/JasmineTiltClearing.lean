import Ternary.JasmineChanceSum

/-! Multiply the pointwise bound by the common denominator. -/
namespace Ternary.JasmineTilt
open Cycle Lift
set_option maxHeartbeats 18950000
set_option maxRecDepth 18956

open Lower Chart FuchsiaSpread FuchsiaRule
open GentianZone GentianWeights
open GentianHead (degree)
open GentianVariance (singles)
open JasmineCoin JasminePower JasmineBase
variable {n r l j k D : Nat} {v : Bool} {B C : Box n} {x : Window n}
open JasmineCensus
open JasmineWalk
open JasmineChance
theorem clearing (h : 0<r) (u : r*k≤D) (v : Bool) (B : Box n) :
    2^k*credit r^(singles B)*within B (breach D v B) ≤ expense r^(singles B)*2^n := by
  have e := Nat.mul_le_mul_left (2^(singles B)) (sum_bound h u v B)
  rw [exact_moment] at e
  apply Nat.le_trans _ e
  rw [credit,Nat.mul_assoc 2 (r+1),Nat.mul_pow]
  exact Nat.le_of_eq (by ac_rfl)

end Ternary.JasmineTilt
