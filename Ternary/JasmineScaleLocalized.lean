import Ternary.JasmineScaleSummed

/-! No second moment of the multiplicity is needed. -/
namespace Ternary.JasmineScale
open Cycle Lift
set_option maxHeartbeats 18980000
set_option maxRecDepth 18986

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
open JasmineEscape
open GentianLedger GentianLift GentianMeeting
variable {H : Nat} {A : List (Box n)}
open JasmineTail
theorem localized (h : 0<r) (u : r*(j+l)≤D) (t : singles B≤l*r^2)
    (H : Nat) (v : Bool) (A : List (Box n)) :
    2^j*within B (charge H v B A) ≤ 2^j*(within B (rebate H v B A)+D*cap H B A)+
      H*singles B*2^n := by
  have e := Nat.mul_le_mul_left (2^j) (summed D H v B A)
  rw [Nat.mul_add,Nat.mul_left_comm (2^j) (H*singles B)] at e
  exact Nat.le_trans e (Nat.add_le_add_left (Nat.mul_le_mul_left _ (single h u t v)) _)

end Ternary.JasmineScale
