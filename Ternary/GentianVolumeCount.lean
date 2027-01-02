import Ternary.GentianVolumeWindow

/-! The exact first-moment payment for a signal. -/
namespace Ternary.GentianVolume
open Cycle Lift
set_option maxHeartbeats 18150000
set_option maxRecDepth 18156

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
theorem absorb (H a l t : Nat) (v : Bool) (A : List (Box n)) :
    (H+2)*a*volume (Alarm v a l t A) ≤
    a*(A.length*2^n)+H*l*census 1 1 (amount H t v A) := by
  have h := census_mono 1 1 (one_site H a l t v A)
  rw [census_mul,census_add,census_mul,census_mul,GentianSelect.mass] at h
  exact h

end Ternary.GentianVolume
