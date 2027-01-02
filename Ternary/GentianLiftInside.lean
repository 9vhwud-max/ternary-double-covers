import Ternary.GentianOrderGlobal

/-! Extracting the two degree terms without subtraction. -/
namespace Ternary.GentianLift
open Cycle Lift
set_option maxHeartbeats 18010000
set_option maxRecDepth 18016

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
def charge (H : Nat) (v : Bool) (B : Box n) (A : List (Box n)) (x : Window n) :=
  whole H (units A x) (span v B)

def rebate (H : Nat) (v : Bool) (B : Box n) (A : List (Box n)) (x : Window n) :=
  advance H (units A x) (span (!v) B)

def drift (H : Nat) (v : Bool) (B : Box n) (A : List (Box n)) (x : Window n) :=
  degree v B x*kept H (units A x)

theorem balance (H : Nat) (v : Bool) (B : Box n) (A : List (Box n)) :
    within B (charge H v B A)+within B (drift H (!v) B A)≤
      within B (rebate H v B A)+within B (drift H v B A) := by
  rw [←plus,←plus]
  exact directed _ _ _ _

end Ternary.GentianLift
