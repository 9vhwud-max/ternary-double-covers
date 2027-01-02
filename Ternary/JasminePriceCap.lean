import Ternary.JasmineSignalLocal

/-! Record both sides of a quota change. -/
namespace Ternary.JasminePrice
open Cycle Lift
set_option maxHeartbeats 19010000
set_option maxRecDepth 19016

open Lower Chart
open GentianChannels (span)
open GentianLedger
variable {α : Type} {L : List α} {n a t D c q : Nat} {B C : Box n}
variable {v : Bool} {U A : List (Box n)} {x : Window n}
open JasmineShift
open JasmineSignal JasmineScale GentianZone GentianWeights GentianLift
open GentianVariance (singles)
variable {r j l : Nat}
def over (H : Nat) (B : Box n) (U : List (Box n)) :=
  within B (fun x => more H (units U x).length)

theorem increment (H : Nat) (B : Box n) (U : List (Box n)) :
    cap (H+1) B U=cap H B U+over H B U := by
  simp only [cap,over,tick H,plus]

end Ternary.JasminePrice
