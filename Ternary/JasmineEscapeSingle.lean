import Ternary.JasmineTiltCancel

/-! A one-sided tail for any endpoint orientation. -/
namespace Ternary.JasmineEscape
open Cycle Lift
set_option maxHeartbeats 18960000
set_option maxRecDepth 18966

open Lower Chart FuchsiaSpread FuchsiaRule
open GentianZone GentianWeights
open GentianHead (degree)
open GentianVariance (singles)
open JasmineCoin JasminePower JasmineBase
variable {n r l j k D : Nat} {v : Bool} {B C : Box n} {x : Window n}
open JasmineCensus
open JasmineWalk
open JasmineChance
open JasmineTilt
theorem single (h : 0<r) (u : r*(j+l)≤D) (t : singles B≤l*r^2) (v : Bool) :
    2^j*within B (breach D v B) ≤ 2^n := by
  have c : 0<credit r :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) h
  exact JasmineTilt.cancel (Nat.pow_pos c) (raising t) (clearing h u v B)

end Ternary.JasmineEscape
