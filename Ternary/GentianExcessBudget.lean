import Ternary.GentianExcessFunding

/-! Absorbing the remaining exponential term. -/
namespace Ternary.GentianExcess
open Cycle Lift
set_option maxHeartbeats 18200000
set_option maxRecDepth 18206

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
theorem scaled (g : Double A) (r : 0<R) (s : n≤R^2)
    (p : 0<a) (f : 140*K*h^2*(2*t+R)≤a) (z : 3*h*(h+1)≤2^j) :
    h*volume (CoMarks A (Excess t j a))≤A.length*2^n := by
  have b := Nat.mul_le_mul_left (h*(h+1)) (split_site A t j a)
  have e := Nat.le_trans
    (Nat.mul_le_mul_right (volume (CoMarks A (Large true j))) z) (exponential g j)
  have d := Nat.mul_le_mul_left h (quota A r s p f)
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos h)
  grind

end Ternary.GentianExcess
