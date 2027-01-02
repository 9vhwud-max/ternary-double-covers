import Ternary.GentianTiltPower

/-! A single numerical margin covers both charges. -/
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
def reserve (h t R : Nat) := 140*K*h^2*(2*t+R)

theorem positive (p : 0<h) (r : 0<R) (t : Nat) : 0<reserve h t R :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos p)) (by omega)

theorem price (r : 0<R) (h t : Nat) :
    K*(4*h^2)+reserve h t R≤144*K*h^2*(2*t+R) := by
  have u := Nat.mul_le_mul_left (4*K*h^2) (show 1≤2*t+R by omega)
  unfold reserve
  grind

end Ternary.GentianTilt
