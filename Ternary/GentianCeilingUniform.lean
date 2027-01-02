import Ternary.GentianCeilingJoint

/-! A single-anchor estimate independent of all multiplicities. -/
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
theorem restricted (H : Nat) (r : 0<R) (s : singles B≤R^2)
    (h : ∀ C∈A, span (!v) B C≤t) :
    2*within B (charge H v B A)≤H*(2*t+R)*2^n := by
  have a := capped H h
  have b := center H v A r s
  have z : 2*within B (charge H v B A)≤2*(t*H*2^n)+H*R*2^n := by omega
  exact Nat.le_trans z (Nat.le_of_eq (by grind))

end Ternary.GentianCeiling
