import Ternary.JasmineCutCombine

/-! The one-anchor inequality at every cap. -/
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
theorem ratio (h : 0<r) (u : r*(j+l)≤D) (t : singles B≤l*r^2)
    (e : ∀ C∈U, Edge v D c q B C) (H : Nat) :
    2^j*c*cap H B U ≤ q*(2^j*c)*H*over H B U+H*(singles B*2^n) := by
  have a := localized h u t H v U
  rw [Nat.mul_assoc H] at a
  exact combine (sum H e) a

end Ternary.JasmineCut
