import Ternary.GentianBalanceStrict

/-! A partner test with a reversed budget. -/
namespace Ternary.GentianFilter
open Cycle Lift
set_option maxHeartbeats 18090000
set_option maxRecDepth 18096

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
def allowed (v : Bool) (t : Nat) (B C : Box n) :=
  decide (0<span v B C ∧ span (!v) B C≤t)

def pool (v : Bool) (t : Nat) (B : Box n) (A : List (Box n)) :=
  A.filter (allowed v t B)

theorem available (v : Bool) (t : Nat) (B : Box n) (A : List (Box n)) :
    ∀ C∈pool v t B A, span (!v) B C≤t := by
  intro C h
  exact (of_decide_eq_true (List.mem_filter.mp h).2).2

end Ternary.GentianFilter
