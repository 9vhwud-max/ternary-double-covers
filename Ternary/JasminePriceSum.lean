import Ternary.JasminePriceCap

/-! A joint bound on drifting and truncated accounts. -/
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
theorem sum (H : Nat) (e : ∀ C∈U, Edge v D c q B C) :
    within B (rebate H v B U)+(D+c)*cap H B U≤
      within B (charge H v B U)+q*c*H*over H B U := by
  unfold cap over rebate charge
  rw [←times,←times,←plus,←plus]
  apply mono
  exact fun _ => at_list H (fun C w => e C (List.mem_filter.mp w).1)

end Ternary.JasminePrice
