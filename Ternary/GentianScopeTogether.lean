import Ternary.GentianSelectTotal

/-! Summing over a sublist of anchors. -/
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
def amount (H t : Nat) (v : Bool) (A : List (Box n)) (x : Window n) :=
  total A (bill H t v A x)

theorem pool_bound (H t : Nat) (v : Bool) (A L : List (Box n))
    (r : 0<R) (s : ∀ B∈L, singles B≤R^2) :
    2*total L (fun B => census 1 1 (fun x => bill H t v A x B)) ≤
    H*(2*t+R)*(L.length*2^n) := by
  induction L with
  | nil => simp
  | cons B L ih =>
    rw [total_cons,List.length_cons,Nat.succ_mul L.length,Nat.add_comm (L.length*2^n),
      Nat.mul_add 2,Nat.mul_add (H*(2*t+R))]
    exact Nat.add_le_add (upper _ _ _ _ _ r (s B (by simp))) (ih (fun C p => s C (by simp [p])))

end Ternary.GentianScope
