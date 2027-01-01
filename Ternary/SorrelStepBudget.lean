import Ternary.SorrelStepLeak

/-! Linear control up to eight blocks. -/
namespace Ternary.SorrelStep
open Cycle Lift
set_option maxHeartbeats 14740000
set_option maxRecDepth 14746

variable {a b c d : Rat} {m n j k : Nat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter Code)
open SorrelTags (Allows Sep)
open SorrelSupply (bulk bulkPos)
open SorrelBlock (decay decayPos)
open SorrelSignals (blocks)
theorem oneBlock : reserve≤leak^300000000 := by
  exact Rat.le_trans (by decide +kernel) (bernoulli 300000000)

theorem eight (q : n≤2400000000) : (8:Rat)/9≤leak^n := by
  apply Rat.le_trans _ (pDown (Rat.le_of_lt positive) below q)
  exact Rat.le_trans (by decide +kernel) (bernoulli 2400000000)

end Ternary.SorrelStep
