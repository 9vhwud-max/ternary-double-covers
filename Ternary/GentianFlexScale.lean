import Ternary.GentianThresholdBridge

/-! No rank order is needed in the directed rim estimate. -/
namespace Ternary.GentianFlex
open Cycle Lift
set_option maxHeartbeats 18240000
set_option maxRecDepth 18246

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
theorem rim (g : Double A) (r : 0<R) (s : n≤R^2)
    (z : 512*K*h^2*(2*t+R)≤n) :
    h*volume (CoMarks A (RimPair t))≤A.length*2^n := by
  apply Nat.le_trans _ (uniform g h t r s)
  apply Nat.mul_le_mul_left
  apply monotone
  rintro x ⟨B,u,C,w,b,c,e⟩
  exact ⟨B,u,C,w,b,c,bridge e z⟩

end Ternary.GentianFlex
