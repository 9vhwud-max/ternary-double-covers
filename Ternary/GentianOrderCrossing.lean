import Ternary.GentianTailBackward

/-! The head cost is paid on the two slices together. -/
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
theorem joint (H : Nat) (v : Bool) (B : Box (n+1)) (A : List (Box (n+1))) :
    (let a := endAt B.1 v; let b := endAt B.1 (!v)
     within B.2 (fun x => GentianBudget.debit H v B.1 a (units A (a,x)))+
     within B.2 (fun x => GentianBudget.debit H v B.1 b (units A (b,x))) ≤
     within B.2 (fun x => payBack H v B.1 a (units A (a,x)))+
     within B.2 (fun x => payBack H v B.1 b (units A (b,x)))) := by
  dsimp only
  rw [←plus,←plus]
  exact mono _ (edge H v B.1 A)

end Ternary.GentianOrder
