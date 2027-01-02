import Ternary.GentianSquareLocal

/-! Averaging before taking the positive part. -/
namespace Ternary.GentianDrift
open Cycle Lift
set_option maxHeartbeats 18060000
set_option maxRecDepth 18066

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
theorem sum_excess (H R : Nat) (v : Bool) (B : Box n) (A : List (Box n)) :
    4*R*within B (drift H v B A) ≤
    4*R*within B (drift H (!v) B A)+H*(singles B*2^n+R^2*2^n) := by
  have h := mono B (local_excess H R v B A)
  simp only [plus,times,GentianWeights.weight,mean v B,variance] at h
  omega

end Ternary.GentianDrift
