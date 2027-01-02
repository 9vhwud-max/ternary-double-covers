import Ternary.JasmineTiltClearing

/-! The two exponential factors cancel without rounding. -/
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
theorem cancel {a b X : Nat} (c : 0<a) (e : b≤2^l*a)
    (p : 2^(j+l)*a*X≤b*2^n) : 2^j*X≤2^n := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos (by decide : 0<2) (n:=l)) c)
  have h := Nat.le_trans p (Nat.mul_le_mul_right (2^n) e)
  rw [Nat.pow_add] at h
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) h

end Ternary.JasmineTilt
