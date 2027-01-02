import Ternary.GentianProjectTransfer

/-! The two signed degree counts written over the naturals. -/
namespace Ternary.GentianHead
open Cycle Lift
set_option maxHeartbeats 17970000
set_option maxRecDepth 17976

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
def degree (v : Bool) : {n : Nat} → Box n → Window n → Nat
  | 0,_,_ => 0
  | _+1,B,x => sid v B.1 x.1+degree v B.2 x.2

theorem span_step (v : Bool) (B C : Box (n+1)) :
    span v B C=firstLoss B.1 v C+span v B.2 C.2 := by
  rw [span,events]
  rfl

end Ternary.GentianHead
