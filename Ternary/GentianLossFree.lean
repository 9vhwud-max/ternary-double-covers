import Ternary.GentianLossWindow

/-! Removing the auxiliary variance parameter. -/
namespace Ternary.GentianLoss
open Cycle Lift
set_option maxHeartbeats 18250000
set_option maxRecDepth 18256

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
open GentianCeiling
open FuchsiaLocal (part)
open FuchsiaSelect (flag paidFlag)
open FuchsiaTransfer (CoMarks)
variable {l : Nat}
open GentianBalance
open GentianFilter
open GentianCost
open GentianSelect
open GentianScope
open GentianMarks
open GentianSignal
open GentianVolume
open GentianCover
open GentianClash
open FuchsiaBasis (K P Q)
open FuchsiaMultiply (Large)
variable {j h : Nat}
open GentianTest
open GentianRange
open GentianExcess
open GentianTilt
open GentianCouple
open FuchsiaRadius (Rim)
open GentianThreshold
open GentianFlex
theorem rare (g : Double A) (w : width h ^ 2≤n) (u : width h*t≤n) :
    h*volume (CoMarks A (RimPair t))≤A.length*2^n := by
  by_cases p : 0<h
  · have d : 0<width h := Nat.mul_pos (by decide) (Nat.pow_pos p)
    obtain ⟨R,r,s,z⟩ := root (Nat.lt_of_lt_of_le (Nat.pow_pos d) w)
    exact rim g r s (feasible z w u)
  rw [show h=0 by omega,Nat.zero_mul]
  exact Nat.zero_le _

end Ternary.GentianLoss
