import Ternary.GentianScopeTogether

/-! An arbitrary list of partners with no structural hypotheses. -/
namespace Ternary.GentianScope
open Cycle Lift
set_option maxHeartbeats 18120000
set_option maxRecDepth 18126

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
theorem ceiling (H t : Nat) (v : Bool) (A : List (Box n))
    (r : 0<R) (s : ∀ B∈A, singles B≤R^2) :
    2*census 1 1 (amount H t v A)≤H*(2*t+R)*(A.length*2^n) := by
  rw [amount_sum]
  exact pool_bound _ _ _ _ _ r s
where
  amount_sum : census 1 1 (amount H t v A) =
      total A (fun B => census 1 1 (fun x => bill H t v A x B)) :=
    census_total 1 1 A (bill H t v A)

end Ternary.GentianScope
