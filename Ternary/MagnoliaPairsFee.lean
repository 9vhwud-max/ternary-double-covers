import Ternary.MagnoliaFeeExponential

/-! A single upper bound for twice the fixed cost. -/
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

theorem fee_power (r : Nat) : 2*Dotterel.fee (2*r) ≤ 2^(7*r+5) := by
  have h := quadratic r
  have z := linear_power r
  have m : 0<2^(7*r) := Nat.pow_pos (by decide)
  rw [Dotterel.fee,Nat.mul_pow,Nat.pow_add]
  rw [show 3*(2*r)*8^(2*r)=6*(r*8^(2*r)) by
    rw [←Nat.mul_assoc,show (3:Nat)*2=6 by decide,Nat.mul_assoc]]
  omega

end Ternary.MagnoliaPairs
