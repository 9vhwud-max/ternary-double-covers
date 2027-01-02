import Ternary.LantanaTraceFourteen

/-! Elementary bounds for powers of two. -/
namespace Ternary.MagnoliaSize
open Cycle Lift
set_option maxHeartbeats 20110000
set_option maxRecDepth 20116

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat}
open KolkwitziaBlend

theorem rank_lt (r : Nat) : r<2^r := by
  induction r with
  | zero => decide
  | succ r ih => rw [Nat.pow_succ]; omega

theorem two_le (hr : 0<r) : 2≤2^r := by
  have e := rank_lt r
  omega

end Ternary.MagnoliaSize
