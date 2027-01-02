import Ternary.GentianFilterEligible

/-! Swapping the eligibility and marking filters. -/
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
theorem commute (v : Bool) (t : Nat) (B : Box n) (A : List (Box n)) (x : Window n) :
    units (pool v t B A) x=(units A x).filter (allowed v t B) := by
  simp only [units,pool,List.filter_filter]
  apply congrArg (fun p => A.filter p)
  funext C
  exact Bool.and_comm _ _

theorem strict (v : Bool) (t : Nat) (h : B∈units A x) :
    (units (pool v t B A) x).length+1≤(units A x).length := by
  rw [commute]
  exact absent _ h (by simp [allowed,reflexive])

end Ternary.GentianFilter
