import Ternary.GentianShiftRestriction

/-! Filtering for marks commutes with restriction in list order. -/
namespace Ternary.GentianShift
open Cycle Lift
set_option maxHeartbeats 17950000
set_option maxRecDepth 17956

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
theorem owners (A : List (Box (n+1))) (y : Cut) (x : Window n) :
    units (tailAt A y) x=(units A (y,x)).map Prod.snd := by
  induction A with
  | nil => rfl
  | cons C A ih =>
    rw [mark_cons]
    have z : tailAt (C::A) y=if overlap y C.1=1 then C.2::tailAt A y else tailAt A y := by
      unfold tailAt
      rw [List.filter_cons]
      by_cases h : overlap y C.1=1
      · rw [ite_eq_left (decide_eq_true h), ite_eq_left h]
        rfl
      · rw [ite_eq_right (by simpa using h), ite_eq_right h]
    rw [z]
    by_cases r : overlap y C.1=1
    · rw [ite_eq_left r,units,List.filter_cons]
      by_cases t : vol x C.2=1
      · rw [ite_eq_left (decide_eq_true t),ite_eq_left ⟨r,t⟩]
        exact congrArg (List.cons C.2) ih
      · rw [ite_eq_right (by simpa using t),ite_eq_right (fun e => t e.2)]
        exact ih
    · rw [ite_eq_right r,ite_eq_right (fun e => r e.1)]
      exact ih

end Ternary.GentianShift
