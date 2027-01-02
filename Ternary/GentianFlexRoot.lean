import Ternary.GentianFlexScale

/-! An elementary choice of a variance scale. -/
namespace Ternary.GentianFlex
open Cycle Lift
set_option maxHeartbeats 18240000
set_option maxRecDepth 18246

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
open GentianMarks
open GentianSignal
open GentianVolume
open GentianCover
open GentianClash
open FuchsiaBasis (K P Q)
open FuchsiaMultiply (Large)
variable {j h : Nat}
open GentianTest
open GentianRange
open GentianExcess
open GentianTilt
open GentianCouple
open FuchsiaRadius (Rim)
open GentianThreshold
theorem root (p : 0<n) : ∃ R : Nat, 0<R ∧ n≤R^2 ∧ R^2≤4*n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases q : 0<n
    · obtain ⟨k,r,s,w⟩ := ih q
      by_cases e : n+1≤k^2
      · exact ⟨k,r,e,by omega⟩
      refine ⟨k+1,by omega,?_,?_⟩
      · have t : (k+1)^2=k^2+2*k+1 := by grind
        omega
      · have h : k≤k^2 := by
          rw [Nat.pow_two]
          exact Nat.le_mul_of_pos_left k r
        have t : (k+1)^2=k^2+2*k+1 := by grind
        omega
    · exact ⟨1,by decide,by omega,by omega⟩

end Ternary.GentianFlex
