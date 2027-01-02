import Ternary.MagnoliaPairsFee

/-! The same bound covers twice the coefficient of the high windows. -/
namespace Ternary.MagnoliaPairs
open Cycle Lift
set_option maxHeartbeats 20160000
set_option maxRecDepth 20166

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat}
open KolkwitziaBlend
open MagnoliaSize
open MagnoliaHeight
open MagnoliaWeights
open MagnoliaTariff
open MagnoliaFee

theorem tail_power (r : Nat) : 2*4^(2*r) ≤ 2^(7*r+5) := by
  have h : 4^(2*r)=2^(2*(2*r)) := by rw [Nat.pow_mul 2 2 (2*r)]
  rw [h, Nat.mul_comm 2, ←Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Ternary.MagnoliaPairs
