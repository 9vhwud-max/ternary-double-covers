import Ternary.GentianLossFree

/-! At a good window every near pair changes support in many places. -/
namespace Ternary.GentianTailwind
open Cycle Lift
set_option maxHeartbeats 18260000
set_option maxRecDepth 18266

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
open GentianLoss
def Separation (t : Nat) (A : List (Box n)) (x : Window n) :=
  ∀ B∈A, ∀ C∈A, vol x B=1 → vol x C=1 →
    pairs B≤pairs C → Rim B C → t<loss C B

theorem sufficient (b : ¬CoMarks A (RimPair t) x) : Separation t A x := by
  intro B u C w p q e d
  apply Nat.lt_of_not_le
  intro z
  exact b ⟨B,u,C,w,p,q,ordered d e z⟩

end Ternary.GentianTailwind
