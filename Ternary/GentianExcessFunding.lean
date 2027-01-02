import Ternary.GentianRangeSecond

/-! Funding the directed part of the threshold. -/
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
theorem quota (A : List (Box n)) (r : 0<R) (s : n≤R^2)
    (p : 0<a) (f : 140*K*h^2*(2*t+R)≤a) :
    (h+1)*volume (Alarm true a (70*K) t A)≤A.length*2^n := by
  have z := dimension (2*h) a (70*K) t true A r s
  have e := Nat.mul_le_mul_right (A.length*2^n) f
  apply Nat.le_of_mul_le_mul_left _ (show 0<4*a by omega)
  grind

end Ternary.GentianExcess
