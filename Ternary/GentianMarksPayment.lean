import Ternary.GentianMarksWitness

/-! Low multiplicity forces a visible charge. -/
namespace Ternary.GentianMarks
open Cycle Lift
set_option maxHeartbeats 18130000
set_option maxRecDepth 18136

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
theorem low (h : Alarm v a l t A x) (z : number A x≤H+1) :
    a≤l*amount H t v A x := by
  obtain ⟨B,u,C,w,b,c,p,g,d⟩ := h
  exact Nat.le_trans g (Nat.mul_le_mul_left _
    (Nat.le_trans (visible z u b (enters w c p d)) (part (bill H t v A x) u)))

end Ternary.GentianMarks
