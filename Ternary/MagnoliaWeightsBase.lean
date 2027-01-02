import Ternary.MagnoliaWeightsHeight

/-! Apply one additional factor for the length constraint. -/
namespace Ternary.MagnoliaWeights
open Cycle Lift
set_option maxHeartbeats 20130000
set_option maxRecDepth 20136

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat}
open KolkwitziaBlend
open MagnoliaSize
open MagnoliaHeight

theorem weight_base (hr : 0<r) (a : Nat) :
    FreesiaIndex.weight r*a ≤ floorBase a^(r+3) := by
  rw [Nat.pow_succ (floorBase a) (r+2)]
  exact Nat.mul_le_mul (Nat.le_trans (weight_le hr) (to_base a _)) (dominates a).2

end Ternary.MagnoliaWeights
