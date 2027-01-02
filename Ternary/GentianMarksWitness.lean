import Ternary.GentianScopeAll

/-! A positive loss with a bounded reverse loss. -/
namespace Ternary.GentianMarks
open Cycle Lift
set_option maxHeartbeats 18130000
set_option maxRecDepth 18136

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
open GentianLift
open GentianCombine
open GentianEnergy
open GentianVariance
open GentianSquare
open GentianDrift
open GentianCeiling
open FuchsiaLocal (part)
open FuchsiaSelect (flag paidFlag)
open FuchsiaTransfer (CoMarks)
variable {l : Nat}
open GentianBalance
open GentianFilter
open GentianCost
open GentianSelect
open GentianScope
def Trigger (v : Bool) (a l t : Nat) (B C : Box n) :=
  0<span v B C ∧ a≤l*span v B C ∧ span (!v) B C≤t

def Alarm (v : Bool) (a l t : Nat) (A : List (Box n)) :=
  CoMarks A (Trigger v a l t)

theorem minimum (h : Alarm v a l t A x) : 2≤number A x := by
  obtain ⟨B,u,C,w,b,c,p,_,d⟩ := h
  have g := strict v t (x:=x) (A:=A) (B:=B)
    (List.mem_filter.mpr ⟨u,decide_eq_true b⟩)
  have k := List.length_pos_of_mem (enters w c p d)
  unfold number
  omega

end Ternary.GentianMarks
