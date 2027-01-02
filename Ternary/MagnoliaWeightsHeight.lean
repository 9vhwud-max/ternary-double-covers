import Ternary.MagnoliaHeightPower

/-! Bound the weight at a mark threshold by four times that threshold. -/
namespace Ternary.MagnoliaWeights
open Cycle Lift
set_option maxHeartbeats 20130000
set_option maxRecDepth 20136

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat}
open KolkwitziaBlend
open MagnoliaSize
open MagnoliaHeight

theorem weight_le (hr : 0<r) : FreesiaIndex.weight r ≤ 2^(r+2) := by
  have h := two_le hr
  rw [FreesiaIndex.weight,Nat.pow_add]
  omega

end Ternary.MagnoliaWeights
