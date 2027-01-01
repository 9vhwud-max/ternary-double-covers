import Ternary.SorrelTailExponential

/-! The sole exceptional length. -/
namespace Ternary.SorrelTail
open Cycle Lift
set_option maxHeartbeats 14760000
set_option maxRecDepth 14766

variable {a b c d : Rat} {m n j k : Nat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter Code)
open SorrelTags (Allows Sep)
open SorrelSupply (bulk bulkPos)
open SorrelBlock (decay decayPos)
open SorrelSignals (blocks)
open SorrelStep (leak reserve)
variable {α ι : Type} [DecidableEq ι] {w : Code ι α} {I : List α} {L : List ι}
def price (k : Nat) := if k=1 then 3 else 2*(bulk*leak)^k

theorem all (h : Sep I w L) (d : L.Nodup) :
    (L.length:Rat)≤price I.length := by
  have a := SorrelLayout.crude h d
  unfold price
  by_cases s : I.length=1
  · rw [ite_eq_left s]
    rw [s] at a
    exact Rat.le_trans a (by decide +kernel)
  rw [ite_eq_right s]
  by_cases t : I.length=0
  · rw [t] at a ⊢
    exact Rat.le_trans a (by decide +kernel)
  exact trits h d (by omega)

end Ternary.SorrelTail
