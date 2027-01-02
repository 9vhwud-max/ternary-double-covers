import Ternary.GentianCeilingUniform

/-! Zero loss for a repeated copy of the anchor. -/
namespace Ternary.GentianBalance
open Cycle Lift
set_option maxHeartbeats 18080000
set_option maxRecDepth 18086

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
theorem reflexive (v : Bool) (B : Box n) : span v B B=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [span_step,ih,firstLoss]
    cases h : B.1 <;> cases v <;> simp [lost,inLetter,clash]

end Ternary.GentianBalance
