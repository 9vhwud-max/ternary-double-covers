import Ternary.GentianTailwindSimultaneous

/-! A fourth-root exceptional bound with explicit powers of two. -/
namespace Ternary.GentianTailwind
open Cycle Lift
set_option maxHeartbeats 18260000
set_option maxRecDepth 18266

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
open GentianFlex
open GentianLoss
theorem simultaneous (g : Double A) (d : 2^162*h^4≤n) (q : 2^81*h^2*t≤n) :
    h*volume (fun x => ¬Separation t A x)≤A.length*2^n := by
  have z : width h=2^81*h^2 := by rw [width,show 2048*K=2^81 by decide]
  have w : width h ^ 2≤n := by
    rw [z,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul]
    exact d
  apply Nat.le_trans _ (rare g w (by rw [z]; exact q : width h*t≤n))
  apply Nat.mul_le_mul_left
  apply monotone
  intro x p
  exact Classical.byContradiction fun b => p (sufficient b)

end Ternary.GentianTailwind
