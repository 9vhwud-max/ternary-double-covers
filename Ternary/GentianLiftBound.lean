import Ternary.GentianLiftInside

/-! Bounded reverse losses pay for the incoming term. -/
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
theorem capped (H : Nat) (h : ∀ C∈A, span (!v) B C≤t) :
    within B (charge H v B A)+within B (drift H (!v) B A)≤
      t*H*2^n+within B (drift H v B A) := by
  apply Nat.le_trans (balance H v B A)
  apply Nat.add_le_add_right
  rw [←weight B (t*H)]
  exact mono _ fun _ => advance_limit _ _ fun b w => h b (List.mem_filter.mp w).1

end Ternary.GentianLift
