import Ternary.GentianCombineIncrement

/-! The linear imbalance cancels on a marked cube. -/
namespace Ternary.GentianCombine
open Cycle Lift
set_option maxHeartbeats 18020000
set_option maxRecDepth 18026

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
theorem mean (v : Bool) (B : Box n) :
    within B (degree v B)=within B (degree (!v) B) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step B v,step B v]
    have f := degrees v B
    simp only [fun x => (f x).1,fun x => (f x).2.1,
      fun x => (f x).2.2.1,fun x => (f x).2.2.2,plus,ih B.2]
    exact Nat.add_comm _ _

end Ternary.GentianCombine
