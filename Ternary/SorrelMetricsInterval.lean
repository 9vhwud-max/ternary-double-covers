import Ternary.SorrelMetricsEvaluation

/-! Paying for the entire middle band. -/
namespace Ternary.SorrelMetrics
open Cycle Lift
set_option maxHeartbeats 14490000
set_option maxRecDepth 14496

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelPanel (half halves)
variable {r t j : Nat} {z : Rat}
open SorrelRange (pass)
open SorrelColumn
open SorrelSum (tot)
open SorrelCorner (Bitset choices sets deg emptySet evalQ)
open SorrelPrice (moment)
open SorrelTransfer (probe Band)
open SorrelSigned (cap capPos capLe)
variable {k : Rat} {U V : Bitset → Rat} {R : Nat}
open SorrelOrigin (weight)
variable {Y X : Rat}
open SorrelSupply (bulk tar bud)
open SorrelSeries (Code)
open SorrelTags (Sep)
open SorrelOutput (P D)
open SorrelSquare (gap)
variable [DecidableEq ι] {w : Code ι α} {I : List α} {L : List ι}
theorem interval (h : Sep I w L) (d : L.Nodup) (p : 1≤b)
    (q : ∀ j, R≤j → j≤2*R → Fit b (k^j)) :
    Band (sets I.length) (weight k I.length) (gap I w L b) R (bud I.length b) := by
  intro j a c
  rw [SorrelDemand.momentId]
  exact point h d p (q j a c)

end Ternary.SorrelMetrics
