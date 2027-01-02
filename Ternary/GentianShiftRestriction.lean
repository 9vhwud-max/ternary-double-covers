import Ternary.GentianBudgetLine

/-! Projecting eligible partners after fixing a head symbol. -/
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
def tailAt (A : List (Box (n+1))) (y : Cut) : List (Box n) :=
  (A.filter (fun C => decide (overlap y C.1=1))).map Prod.snd

theorem mark_cons (C : Box (n+1)) (A : List (Box (n+1))) (x : Window n) (y : Cut) :
    units (C::A) (y,x) =
      if overlap y C.1=1 ∧ vol x C.2=1 then C::units A (y,x) else units A (y,x) := by
  unfold units
  by_cases h : overlap y C.1=1 <;> by_cases k : vol x C.2=1 <;>
    simp [vol,unitProduct,h,k]

end Ternary.GentianShift
