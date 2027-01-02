import Ternary.GentianCoverUnrestricted

/-! A dimension-only choice of variance parameter. -/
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
theorem dimension (H a l t : Nat) (v : Bool) (A : List (Box n))
    (r : 0<R) (s : n≤R^2) :
    2*((H+2)*a)*volume (Alarm v a l t A) ≤
      (2*a+l*H^2*(2*t+R))*(A.length*2^n) := by
  apply arbitrary _ _ _ _ _ _ r
  intro B _
  have := all_sides B
  omega

end Ternary.GentianCover
