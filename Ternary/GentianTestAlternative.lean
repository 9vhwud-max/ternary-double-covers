import Ternary.GentianTestTest

/-! Every crossing either pays the tilt or the directed signal. -/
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
theorem split_site (A : List (Box n)) (t j a : Nat) :
    volume (CoMarks A (Excess t j a))≤
    volume (CoMarks A (Large true j))+volume (Alarm true a (70*K) t A) := by
  apply vol_add
  rintro x ⟨B,u,C,w,b,c,h⟩
  rcases split_pair h with e|e
  · exact Or.inl ⟨B,u,C,w,b,c,e⟩
  · exact Or.inr ⟨B,u,C,w,b,c,e⟩

end Ternary.GentianTest
