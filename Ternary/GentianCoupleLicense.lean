import Ternary.GentianTiltPrice

/-! A crossing defined entirely by pair sides. -/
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
def Breach (h t R : Nat) (B C : Box n) :=
  loss C B≤t ∧
  n+P*pairs B+3*P*loss B C+144*K*h^2*(2*t+R) ≤
    6*pairs B+2*P*distance B C+5*Q*loss C B

theorem excess (r : 0<R) (u : Breach h t R B C) :
    Excess t (4*h^2) (reserve h t R) B C := by
  refine ⟨u.1,?_⟩
  have := u.2
  have := price r h t
  omega

end Ternary.GentianCouple
