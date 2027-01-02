import Ternary.GentianCoverUniform

/-! The two meanings of an oriented signal. -/
namespace Ternary.GentianClash
open Cycle Lift
set_option maxHeartbeats 18170000
set_option maxRecDepth 18176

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
theorem up (a l t : Nat) (B C : Box n) :
    Trigger true a l t B C ↔ 0<contrary B C ∧ a≤l*contrary B C ∧ loss C B≤t := by
  simp only [Trigger,GentianChannels.eq_true,Bool.not_true,GentianChannels.eq_false]

theorem down (a l t : Nat) (B C : Box n) :
    Trigger false a l t B C ↔ 0<loss C B ∧ a≤l*loss C B ∧ contrary B C≤t := by
  simp only [Trigger,GentianChannels.eq_false,Bool.not_false,GentianChannels.eq_true]

end Ternary.GentianClash
