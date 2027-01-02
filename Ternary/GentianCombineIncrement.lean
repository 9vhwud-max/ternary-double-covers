import Ternary.GentianLiftBound

/-! The two signed degrees after adjoining one axis. -/
namespace Ternary.GentianCombine
open Cycle Lift
set_option maxHeartbeats 18020000
set_option maxRecDepth 18026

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
theorem degrees (v : Bool) (B : Box (n+1)) (x : Window n) :
    degree v B (endAt B.1 v,x)=1-isPair B.1+degree v B.2 x ∧
    degree (!v) B (endAt B.1 v,x)=degree (!v) B.2 x ∧
    degree v B (endAt B.1 (!v),x)=degree v B.2 x ∧
    degree (!v) B (endAt B.1 (!v),x)=1-isPair B.1+degree (!v) B.2 x := by
  have f := indicators v B.1
  have g := indicators (!v) B.1
  rw [Bool.not_not] at g
  simp only [degree,f.1,f.2,g.1,g.2,Nat.zero_add,and_self]

end Ternary.GentianCombine
