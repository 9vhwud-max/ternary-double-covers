import Ternary.MagnoliaFeePolynomial

/-! Use a single binary exponent for the other terms. -/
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

theorem linear_power (r : Nat) : r*8^(2*r) ≤ 2^(7*r) := by
  have h := Nat.mul_le_mul_right (8^(2*r)) (Nat.le_of_lt (rank_lt r))
  have e : 8^(2*r)=2^(3*(2*r)) := by rw [Nat.pow_mul 2 3]
  rw [e,←Nat.pow_add,show r+3*(2*r)=7*r by omega] at h
  rw [e]
  exact h

end Ternary.MagnoliaFee
