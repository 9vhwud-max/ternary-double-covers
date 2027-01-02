import Ternary.GentianSplitReturn

/-! Separating the outgoing head contribution. -/
namespace Ternary.GentianTail
open Cycle Lift
set_option maxHeartbeats 17990000
set_option maxRecDepth 17996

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
theorem out_face (H : Nat) (v : Bool) (B : Box (n+1)) (A : List (Box (n+1)))
    (y : Cut) :
    within B.2 (fun x => outgoing H v B A (y,x)) =
      within B.2 (fun x => GentianBudget.debit H v B.1 y (units A (y,x)))+
      within B.2 (outgoing H v B.2 (tailAt A y)) := by
  rw [←plus]
  exact congrArg (within B.2) (funext (out_step H v B A y))

end Ternary.GentianTail
