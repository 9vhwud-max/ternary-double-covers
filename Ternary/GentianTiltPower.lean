import Ternary.GentianExcessBudget

/-! A quadratic integer exponent suffices at every scale. -/
namespace Ternary.GentianTilt
open Cycle Lift
set_option maxHeartbeats 18210000
set_option maxRecDepth 18216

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
theorem binary (t : Nat) : t+1≤2^t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => rw [Nat.pow_succ]; omega

theorem power (h : Nat) : 3*h*(h+1)≤2^(4*h^2) := by
  have z := Nat.pow_le_pow_left (binary (2*h^2)) 2
  rw [←Nat.pow_mul,show 2*h^2*2=4*h^2 by grind] at z
  apply Nat.le_trans _ z
  have w : h≤h^2 := by
    cases h with
    | zero => decide
    | succ k => rw [Nat.pow_two,Nat.mul_succ]; omega
  have u := Nat.mul_le_mul_left (3*h) w
  have i := Nat.mul_le_mul_right (h^2) w
  grind

end Ternary.GentianTilt
