import Ternary.GentianTestAlternative

/-! The exponential cost before switching. -/
namespace Ternary.GentianRange
open Cycle Lift
set_option maxHeartbeats 18190000
set_option maxRecDepth 18196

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
theorem exponential (g : Double A) (j : Nat) :
    2^j*volume (CoMarks A (Large true j))≤3*(A.length*2^n) := by
  have h := FuchsiaTransfer.markTest g j (Large true j) (fun _ _ e => e)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<FuchsiaLedger.low)
  rw [←Nat.mul_assoc,←Nat.mul_assoc]
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (by decide))

end Ternary.GentianRange
