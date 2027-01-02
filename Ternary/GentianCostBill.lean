import Ternary.GentianFilterSwap

/-! The actual charge to one anchor and its upper bound. -/
namespace Ternary.GentianCost
open Cycle Lift
set_option maxHeartbeats 18100000
set_option maxRecDepth 18106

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
def bill (H t : Nat) (v : Bool) (A : List (Box n)) (x : Window n) (B : Box n) :=
  seen true x B * charge H v B (pool v t B A) x

theorem upper (H t : Nat) (v : Bool) (A : List (Box n)) (B : Box n)
    (r : 0<R) (s : singles B≤R^2) :
    2*census 1 1 (fun x => bill H t v A x B)≤H*(2*t+R)*2^n :=
  restricted H r s (available v t B A)

end Ternary.GentianCost
