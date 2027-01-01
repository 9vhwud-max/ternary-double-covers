import Ternary.SorrelBalanceFirst

/-! Handling incomplete terminal blocks. -/
namespace Ternary.SorrelBalance
open Cycle Lift
set_option maxHeartbeats 14750000
set_option maxRecDepth 14756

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
theorem long (s : 8≤blocks n) : 3*decay^(blocks n)≤leak^n := by
  apply Rat.le_trans (longer s)
  have v : n≤300000000*(blocks n+1) := by unfold blocks; omega
  apply Rat.le_trans _ (pDown (Rat.le_of_lt SorrelStep.positive) SorrelStep.below v)
  rw [pMul]
  exact powerLe (by decide +kernel) SorrelStep.oneBlock _

end Ternary.SorrelBalance
