import Ternary.GentianVarianceNumber

/-! The exact centered second moment. -/
namespace Ternary.GentianVariance
open Cycle Lift
set_option maxHeartbeats 18040000
set_option maxRecDepth 18046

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
theorem variance (v : Bool) (B : Box n) :
    within B (energy v B)=singles B*2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step B v,←plus]
    have e : (1-isPair B.1)^2=1-isPair B.1 := by cases B.1 <;> rfl
    simp only [pair v B,e,plus,times,GentianWeights.weight,ih B.2]
    rw [singles,Nat.pow_succ]
    grind

end Ternary.GentianVariance
