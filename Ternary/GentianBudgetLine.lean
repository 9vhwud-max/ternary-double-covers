import Ternary.GentianBudgetPoint

/-! The directed inequality on each marked edge. -/
namespace Ternary.GentianBudget
open Cycle Lift
set_option maxHeartbeats 17940000
set_option maxRecDepth 17946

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
theorem edge (H : Nat) (v : Bool) (s : Side) (A : List (Box (n+1))) (x : Window n) :
    (let a := endAt s v; let b := endAt s (!v)
     debit H v s a (units A (a,x)) + debit H v s b (units A (b,x)) ≤
       payBack H v s a (units A (a,x)) + payBack H v s b (units A (b,x))) := by
  cases s with
  | one a => exact thin _ _ _ _ _ (same A x a v) (vanish_other A _ x v)
  | omitOne a =>
    have z (L : List (Box (n+1))) : whole H L (firstLoss (.omitOne a) v)=0 :=
      vanish _ _ (fun _ _ => off _ _ _)
    simp [debit,z,sid,isPair]

end Ternary.GentianBudget
