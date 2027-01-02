import Ternary.MagnoliaTariffPalette

/-! Control the quadratic term of the fixed array cost. -/
namespace Ternary.MagnoliaFee
open Cycle Lift
set_option maxHeartbeats 20150000
set_option maxRecDepth 20156

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat}
open KolkwitziaBlend
open MagnoliaSize
open MagnoliaHeight
open MagnoliaWeights
open MagnoliaTariff

theorem quadratic (r : Nat) : r^2 ≤ 2^(7*r) := by
  have h := Nat.pow_le_pow_left (Nat.le_of_lt (rank_lt r)) 2
  rw [←Nat.pow_mul] at h
  exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by omega))

end Ternary.MagnoliaFee
