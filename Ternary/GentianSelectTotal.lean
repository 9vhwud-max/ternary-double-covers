import Ternary.GentianSelectMarks

/-! All occurrences contribute the same marginal. -/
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
theorem mass (A : List (Box n)) :
    census 1 1 (number A)=A.length*2^n := by
  have z : number A=(fun x => total A (fun B => seen true x B)) := funext (count A)
  rw [z,census_total]
  simp only [population]
  clear z
  induction A with
  | nil => simp
  | cons B A ih =>
    rw [total_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

end Ternary.GentianSelect
