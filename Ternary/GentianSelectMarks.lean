import Ternary.GentianCostOwner

/-! Reading actual occurrences as the marked mass. -/
namespace Ternary.GentianSelect
open Cycle Lift
set_option maxHeartbeats 18110000
set_option maxRecDepth 18116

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
def number (A : List (Box n)) (x : Window n) := (units A x).length

theorem count (A : List (Box n)) (x : Window n) :
    number A x=total A (fun B => seen true x B) := by
  induction A with
  | nil => rfl
  | cons B A ih =>
    unfold number units at ih ⊢
    rw [total_cons,marked,List.filter_cons]
    by_cases e : vol x B=1
    · rw [ite_eq_left e,ite_eq_left (decide_eq_true e),List.length_cons,ih,Nat.add_comm]
    · rw [ite_eq_right e,ite_eq_right (by simpa using e),ih,Nat.zero_add]

end Ternary.GentianSelect
