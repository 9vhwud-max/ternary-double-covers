import Ternary.MagnoliaTariffOrder

/-! A common base bound on the full label coefficient. -/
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

theorem palette_fee (a E : Nat) :
    LantanaShapes.budget 2 E ≤ floorBase a ^ (2*E^2) := by
  rw [LantanaShapes.budget,show 2*E^2=E^2+E^2 by omega]
  exact price_mul (Nat.le_trans (Nat.le_of_lt (rank_lt _)) (to_base a _)) (to_base a _)

end Ternary.MagnoliaTariff
