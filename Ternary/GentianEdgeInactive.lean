import Ternary.GentianMeetingCommon

/-! No charge at the opposite endpoint or along a pair. -/
namespace Ternary.GentianEdge
open Cycle Lift
set_option maxHeartbeats 17930000
set_option maxRecDepth 17936

open Lower Chart FuchsiaSpread FuchsiaRule FuchsiaLetters
variable {n t m a H R : Nat} {v : Bool} {s e : Side} {x : Window n}
variable {B C : Box n} {A : List (Box n)} {α : Type} {L U : List α}
open GentianZone
open GentianWeights
open GentianLedger
open GentianTruncate
open GentianChannels
open GentianMeeting
def sid (v : Bool) (s : Side) (y : Cut) : Nat :=
  if isPair s=0 ∧ y=endAt s v then 1 else 0

theorem indicators (v : Bool) (s : Side) :
    sid v s (endAt s v)=1-isPair s ∧ sid v s (endAt s (!v))=0 := by
  cases s <;> cases v <;> simp [sid,endAt,isPair]

theorem opposite (s e : Side) (v : Bool)
    (h : overlap (endAt s (!v)) e=1) : lost v s e=0 := by
  cases s with
  | omitOne a => exact off a v e
  | one a =>
    cases e with
    | one b => revert h; revert v a b; decide
    | omitOne b => revert h; revert v a b; decide

end Ternary.GentianEdge
