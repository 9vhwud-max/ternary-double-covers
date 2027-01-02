import Ternary.GentianHeadSigns

/-! Two directed scores on a marked cube. -/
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
def outgoing (H : Nat) (v : Bool) (B : Box n) (A : List (Box n)) (x : Window n) :=
  whole H (units A x) (span v B)+degree (!v) B x*kept H (units A x)

def incoming (H : Nat) (v : Bool) (B : Box n) (A : List (Box n)) (x : Window n) :=
  advance H (units A x) (span (!v) B)+degree v B x*kept H (units A x)

theorem base (H : Nat) (v : Bool) (B : Box 0) (A : List (Box 0)) (x : Window 0) :
    outgoing H v B A x≤incoming H v B A x := by
  unfold outgoing
  rw [vanish _ (span v B) (fun _ _ => rfl),degree,Nat.zero_mul]
  exact Nat.zero_le _

end Ternary.GentianHead
