import Ternary.SorrelStepBudget

/-! Comparing the two exponential penalties after eight blocks. -/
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
theorem longer (q : 8≤m) : 3*decay^m≤reserve^(m+1) := by
  have a := powerLe (Rat.le_of_lt decayPos) (show decay≤reserve by decide +kernel) (m-8)
  have z := mulLe (show 3*decay^8≤reserve^9 by decide +kernel) a
    (Rat.pow_nonneg (Rat.le_of_lt decayPos)) (by decide +kernel)
  rw [Rat.mul_assoc,←pAdd,←pAdd,show 8+(m-8)=m by omega,
      show 9+(m-8)=m+1 by omega] at z
  exact z

end Ternary.SorrelBalance
