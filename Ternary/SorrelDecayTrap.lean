import Ternary.SorrelMetricsInterval

/-! Filtering the square array of a separated family. -/
namespace Ternary.SorrelDecay
open Cycle Lift
set_option maxHeartbeats 14500000
set_option maxRecDepth 14506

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
open SorrelMetrics (Fit)
open SorrelReduction (bill)
theorem separated (h : Sep I w L) (d : L.Nodup) (p : 1≤k)
    (t : 8≤k^I.length) (s : 1≤m) (e : b=k^m)
    (q : ∀ j, 96*m≤j → j≤2*(96*m) → Fit b (k^j)) :
    half*P I w L b (emptySet I.length) ≤
      bill I.length m (D I w L b) b (b^384)+9^(96*m)*bud I.length b := by
  have v : 1≤b := e.symm ▸ pOne p m
  have a := SorrelMetrics.interval h d v q
  have u := SorrelFactor.total h d b
  have r := SorrelCombined.filter t (by grind) s
    (fun w' => (SorrelOutput.pos I w L b w').1)
    (fun w' => (SorrelOutput.pos I w L b w').2)
    (SorrelSupply.budget I.length (show 0<b by grind)) u a
  rw [←e] at r
  exact r

end Ternary.SorrelDecay
