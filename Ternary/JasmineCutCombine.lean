import Ternary.JasminePriceSum

/-! Eliminate the common surcharge. -/
namespace Ternary.JasmineCut
open Cycle Lift
set_option maxHeartbeats 19020000
set_option maxRecDepth 19026

open Lower Chart
open GentianChannels (span)
open GentianLedger
variable {α : Type} {L : List α} {n a t D c q : Nat} {B C : Box n}
variable {v : Bool} {U A : List (Box n)} {x : Window n}
open JasmineShift
open JasmineSignal JasmineScale GentianZone GentianWeights GentianLift
open GentianVariance (singles)
variable {r j l : Nat}
open JasminePrice
theorem combine {f g K P Y S H : Nat} (h : f+(D+c)*K≤g+q*c*H*P)
    (a : Y*g≤Y*(f+D*K)+H*S) :
    Y*c*K≤q*(Y*c)*H*P+H*S := by
  have z := Nat.mul_le_mul_left Y h
  grind

end Ternary.JasmineCut
