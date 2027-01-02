import Ternary.GentianThresholdRim

/-! Absorption of the full direction-change penalty. -/
namespace Ternary.GentianThreshold
open Cycle Lift
set_option maxHeartbeats 18230000
set_option maxRecDepth 18236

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
theorem bridge (u : RimPair t B C) (s : 512*K*h^2*(2*t+R)≤n) :
    Breach h t R B C := by
  obtain ⟨⟨p,q⟩,d,z⟩ := u
  refine ⟨d,?_⟩
  have i : 32*(144*K*h^2*(2*t+R))≤9*n := by
    have b := Nat.mul_le_mul_left 9 s
    grind
  have f : 32*(3*P*loss B C)≤3*n+96*Q*loss C B := by
    have b := Nat.mul_le_mul_left 3 z
    grind
  simp only [show P=68719476736 by decide, show Q=147573952589676412928 by decide] at *
  omega

end Ternary.GentianThreshold
