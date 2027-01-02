import Ternary.GentianSplitCharge

/-! The matching decomposition of the return term. -/
namespace Ternary.GentianSplit
open Cycle Lift
set_option maxHeartbeats 17980000
set_option maxRecDepth 17986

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
theorem in_step (H : Nat) (v : Bool) (B : Box (n+1)) (A : List (Box (n+1)))
    (y : Cut) (x : Window n) :
    incoming H v B A (y,x)=payBack H v B.1 y (units A (y,x))+
    incoming H v B.2 (tailAt A y) x := by
  unfold incoming payBack
  have z : span (!v) B=(fun C => firstLoss B.1 (!v) C+span (!v) B.2 C.2) :=
    funext (span_step (!v) B)
  erw [z,advance_split H (units A (y,x)) Prod.snd (firstLoss B.1 (!v)) (span (!v) B.2),degree,
    Nat.add_mul,owners,kept_map]
  exact Nat.add_add_add_comm _ _ _ _

end Ternary.GentianSplit
