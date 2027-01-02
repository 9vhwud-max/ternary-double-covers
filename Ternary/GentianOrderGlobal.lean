import Ternary.GentianOrderCrossing

/-! Directed switching on the entire marked cube. -/
namespace Ternary.GentianOrder
open Cycle Lift
set_option maxHeartbeats 18000000
set_option maxRecDepth 18006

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
theorem directed (H : Nat) (v : Bool) (B : Box n) (A : List (Box n)) :
    within B (outgoing H v B A)≤within B (incoming H v B A) := by
  induction n with
  | zero => exact mono _ (base H v B A)
  | succ n ih =>
    rw [step B v,step B v,out_face,out_face,in_face,in_face]
    rw [Nat.add_add_add_comm,
      Nat.add_add_add_comm (within _ (fun x => payBack _ _ _ _ _))]
    exact Nat.add_le_add (joint H v B A) (Nat.add_le_add (ih _ _) (ih _ _))

end Ternary.GentianOrder
