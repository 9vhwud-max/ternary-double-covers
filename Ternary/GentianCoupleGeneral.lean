import Ternary.GentianCoupleLicense

/-! A scale-dependent simultaneous bound. -/
namespace Ternary.GentianCouple
open Cycle Lift
set_option maxHeartbeats 18220000
set_option maxRecDepth 18226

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
theorem monotone {D E : Window n → Prop} (p : ∀ x, D x → E x) :
    volume D≤volume E := by
  apply census_mono
  intro x
  apply paidFlag
  intro e
  unfold flag
  rw [ite_eq_left (p x e)]
  exact Nat.le_refl _

theorem uniform (g : Double A) (h t : Nat) (r : 0<R) (s : n≤R^2) :
    h*volume (CoMarks A (Breach h t R))≤A.length*2^n := by
  by_cases p : 0<h
  · apply Nat.le_trans _ (scaled g r s (positive p r t) (Nat.le_refl _) (power h))
    apply Nat.mul_le_mul_left
    apply monotone
    rintro x ⟨B,u,C,w,b,c,e⟩
    exact ⟨B,u,C,w,b,c,excess r e⟩
  rw [show h=0 by omega,Nat.zero_mul]
  exact Nat.zero_le _

end Ternary.GentianCouple
