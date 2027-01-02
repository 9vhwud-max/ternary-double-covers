import Ternary.GentianMarksPayment

/-! Paying only the residual at low multiplicity. -/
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
theorem combine {N Q : Nat} (m : 2≤N) (p : N≤H+1 → a≤l*Q) :
    (H+2)*a≤a*N+H*l*Q := by
  by_cases e : N≤H+1
  · have z := Nat.mul_le_mul_left H (p e)
    have g := Nat.mul_le_mul_left a m
    grind
  · have z := Nat.mul_le_mul_right a (show H+2≤N by omega)
    grind

end Ternary.GentianSignal
