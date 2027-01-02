import Ternary.GentianRangeFirst

/-! The simultaneous two-parameter exception estimate. -/
namespace Ternary.GentianRange
open Cycle Lift
set_option maxHeartbeats 18190000
set_option maxRecDepth 18196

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
theorem toll (g : Double A) (H t j a : Nat) (r : 0<R) (s : n≤R^2) :
    (H+2)*a*2^j*volume (CoMarks A (Excess t j a)) ≤
    (3*((H+2)*a)+(a+35*K*H^2*(2*t+R))*2^j)*(A.length*2^n) := by
  have b := Nat.mul_le_mul_left ((H+2)*a*2^j) (split_site A t j a)
  have e := Nat.mul_le_mul_left ((H+2)*a) (exponential g j)
  have d := Nat.mul_le_mul_left (2^j) (dimension H a (70*K) t true A r s)
  grind

end Ternary.GentianRange
