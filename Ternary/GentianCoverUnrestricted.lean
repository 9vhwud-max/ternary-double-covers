import Ternary.GentianVolumeCount

/-! A two-sided switching inequality with no multiplicity assumption. -/
namespace Ternary.GentianCover
open Cycle Lift
set_option maxHeartbeats 18160000
set_option maxRecDepth 18166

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
theorem arbitrary (H a l t : Nat) (v : Bool) (A : List (Box n))
    (r : 0<R) (s : ∀ B∈A, singles B≤R^2) :
    2*((H+2)*a)*volume (Alarm v a l t A) ≤
      (2*a+l*H^2*(2*t+R))*(A.length*2^n) := by
  have y := Nat.mul_le_mul_left 2 (absorb H a l t v A)
  have z := Nat.mul_le_mul_left (H*l) (ceiling H t v A r s)
  grind

end Ternary.GentianCover
