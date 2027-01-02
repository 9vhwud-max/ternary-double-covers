import Ternary.GentianEnergyPairing

/-! Counting the singleton sides. -/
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
def singles : {n : Nat} → Box n → Nat
  | 0,_ => 0
  | _+1,B => (1-isPair B.1)+singles B.2

theorem all_sides (B : Box n) : pairs B+singles B=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := ih B.2
    cases h : B.1 <;> simp only [pairs,singles,h,isPair] <;> omega

end Ternary.GentianVariance
