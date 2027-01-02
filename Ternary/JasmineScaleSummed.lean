import Ternary.JasmineTailDrift

/-! Keep the actual cap usage inside the drift estimate. -/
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
def cap (H : Nat) (B : Box n) (A : List (Box n)) :=
  within B (fun x => kept H (units A x))

theorem summed (D H : Nat) (v : Bool) (B : Box n) (A : List (Box n)) :
    within B (charge H v B A) ≤ within B (rebate H v B A)+D*cap H B A+
      H*singles B*within B (breach D v B) := by
  have t := mono B (drift_bound D H v B A)
  simp only [plus,times] at t
  have z := balance H v B A
  unfold cap; omega

end Ternary.JasmineScale
