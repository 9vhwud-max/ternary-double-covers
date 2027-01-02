import Ternary.GentianCoupleGeneral

/-! Near half the pair rank in either order. -/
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
def RimPair (t : Nat) (B C : Box n) :=
  Rim B C ∧ loss C B≤t ∧ 32*P*loss B C≤n+32*Q*loss C B

theorem ordered (e : Rim B C) (p : pairs B≤pairs C) (z : loss C B≤t) :
    RimPair t B C := by
  refine ⟨e,z,?_⟩
  have b := Nat.mul_le_mul (show 32*P≤32*Q by decide) (orient p)
  omega

end Ternary.GentianThreshold
