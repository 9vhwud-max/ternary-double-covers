import Ternary.GentianFlexRoot

/-! A natural-number fourth-root range for the exception count. -/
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
def width (h : Nat) := 2048*K*h^2

theorem feasible (z : R^2≤4*n)
    (w : width h ^ 2≤n) (u : width h*t≤n) :
    512*K*h^2*(2*t+R)≤n := by
  have b := Nat.mul_le_mul w z
  have p : width h*R≤2*n := by
    apply Nat.le_of_not_gt
    intro d
    have f := Nat.pow_lt_pow_left d (by decide : 2≠0)
    rw [Nat.mul_pow,Nat.mul_pow] at f
    grind
  unfold width at u p
  have e : 4*(512*K*h^2*(2*t+R))=2*(2048*K*h^2*t)+2048*K*h^2*R := by grind
  omega

end Ternary.GentianLoss
