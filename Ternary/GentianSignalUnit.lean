import Ternary.GentianSignalThreshold

/-! A single window may have arbitrarily many partners. -/
namespace Ternary.GentianSignal
open Cycle Lift
set_option maxHeartbeats 18140000
set_option maxRecDepth 18146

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
theorem one_site (H a l t : Nat) (v : Bool) (A : List (Box n)) (x : Window n) :
    (H+2)*a*flag (Alarm v a l t A x)≤
      a*number A x+H*l*amount H t v A x := by
  unfold flag
  split
  · rename_i h
    rw [Nat.mul_one]
    exact combine (minimum h) (low h)
  · rw [Nat.mul_zero]; exact Nat.zero_le _

end Ternary.GentianSignal
