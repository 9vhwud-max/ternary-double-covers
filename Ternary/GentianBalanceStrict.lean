import Ternary.GentianBalanceDiagonal

/-! Removing the anchor frees at least one place. -/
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
theorem absent {b : α} (p : α → Bool) (h : b∈L) (z : p b=false) :
    (L.filter p).length+1≤L.length := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rw [List.filter_cons,List.length_cons]
    rcases List.mem_cons.mp h with rfl|m
    · simp only [z,Bool.false_eq_true,ite_false]
      exact Nat.succ_le_succ (List.length_filter_le _ _)
    · have := ih m
      split
      · rw [List.length_cons]; omega
      · omega

end Ternary.GentianBalance
