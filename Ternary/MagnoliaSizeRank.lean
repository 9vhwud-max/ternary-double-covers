import Ternary.MagnoliaSizeBinary

/-! Compare the row count and the additive overhead with the mark threshold. -/
namespace Ternary.MagnoliaSize
open Cycle Lift
set_option maxHeartbeats 20110000
set_option maxRecDepth 20116

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat}
open KolkwitziaBlend

theorem size_bounds (hr : 0<r) : r≤2^r ∧ r+3≤2*2^r ∧ 7*r+5≤12*2^r := by
  have e := rank_lt r
  have h := two_le hr
  omega

end Ternary.MagnoliaSize
