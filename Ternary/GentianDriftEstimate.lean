import Ternary.GentianDriftSum

/-! A bound for every positive integer scale. -/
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
theorem center (H : Nat) (v : Bool) (A : List (Box n))
    (r : 0<R) (s : singles B≤R^2) :
    2*within B (drift H v B A)≤
    2*within B (drift H (!v) B A)+H*R*2^n := by
  have h := sum_excess H R v B A
  have z := Nat.mul_le_mul_left H (Nat.mul_le_mul_right (2^n) s)
  apply Nat.le_of_mul_le_mul_left _ (show 0<2*R by omega)
  grind

end Ternary.GentianDrift
