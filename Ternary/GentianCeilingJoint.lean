import Ternary.GentianDriftEstimate

/-! Removing the degree imbalance. -/
namespace Ternary.GentianCeiling
open Cycle Lift
set_option maxHeartbeats 18070000
set_option maxRecDepth 18076

open Lower Chart FuchsiaSpread FuchsiaRule FuchsiaLetters
variable {n t m a H R : Nat} {v : Bool} {s e : Side} {x : Window n}
variable {B C : Box n} {A : List (Box n)} {α : Type} {L U : List α}
open GentianZone
open GentianWeights
open GentianLedger
open GentianTruncate
open GentianChannels
open GentianMeeting
open GentianEdge
open GentianBudget
open GentianShift
open GentianProject
open GentianHead
open GentianSplit
open GentianTail
open GentianOrder
open GentianLift
open GentianCombine
open GentianEnergy
open GentianVariance
open GentianSquare
open GentianDrift
theorem actual (H : Nat) (v : Bool) (A : List (Box n)) (r : 0<R) (s : singles B≤R^2) :
    2*within B (charge H v B A)≤
    2*within B (rebate H v B A)+H*R*2^n := by
  have := center H v A r s
  have := balance H v B A
  omega

end Ternary.GentianCeiling
