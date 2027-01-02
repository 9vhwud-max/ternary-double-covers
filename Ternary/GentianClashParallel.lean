import Ternary.GentianClashConflict

/-! Two uniform bounds with the same price. -/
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
theorem union (H a l t : Nat) (A : List (Box n)) (r : 0<R) (s : n≤R^2) :
    (H+2)*a*volume (fun x => Alarm true a l t A x ∨ Alarm false a l t A x) ≤
    (2*a+l*H^2*(2*t+R))*(A.length*2^n) := by
  have h := vol_add (D:=fun x => Alarm true a l t A x ∨ Alarm false a l t A x)
    (E:=Alarm true a l t A) (F:=Alarm false a l t A) (fun _ w => w)
  have p := Nat.mul_le_mul_left ((H+2)*a) h
  rw [Nat.mul_add] at p
  have q := dimension H a l t true A r s
  have u := dimension H a l t false A r s
  rw [Nat.mul_assoc 2] at q u
  omega

end Ternary.GentianClash
