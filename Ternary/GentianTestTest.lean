import Ternary.GentianClashParallel

/-! A linear threshold without a singleton disagreement term. -/
namespace Ternary.GentianTest
open Cycle Lift
set_option maxHeartbeats 18180000
set_option maxRecDepth 18186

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
def Excess (t j a : Nat) (B C : Box n) :=
  loss C B≤t ∧
  K*j+n+P*pairs B+3*P*loss B C+a ≤
    6*pairs B+2*P*distance B C+5*Q*loss C B

theorem split_pair (h : Excess t j a B C) :
    Large true j B C ∨ Trigger true a (70*K) t B C := by
  by_cases p : Large true j B C
  · exact Or.inl p
  right
  apply (up _ _ _ _ _).mpr
  unfold Large FuchsiaGain.earn FuchsiaGain.spend at p
  simp only [opt,ite_true] at p
  refine ⟨?_,?_,h.1⟩
  · apply Nat.lt_of_not_le
    intro z
    rw [show contrary B C=0 by omega,Nat.mul_zero] at p
    have := h.2
    omega
  · have := h.2
    omega

end Ternary.GentianTest
