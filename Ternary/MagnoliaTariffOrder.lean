import Ternary.MagnoliaWeightsBase

/-! Amplify the weight factor by the switch power. -/
namespace Ternary.MagnoliaTariff
open Cycle Lift
set_option maxHeartbeats 20140000
set_option maxRecDepth 20146

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat}
open KolkwitziaBlend
open MagnoliaSize
open MagnoliaHeight
open MagnoliaWeights

theorem price_weight (hr : 0<r) (a E : Nat) :
    (FreesiaIndex.weight r*a)^(r*E) ≤ floorBase a ^ ((r+3)*(r*E)) := by
  rw [Nat.pow_mul (floorBase a)]
  exact Nat.pow_le_pow_left (weight_base hr a) _

end Ternary.MagnoliaTariff
