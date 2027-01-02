import Ternary.MagnoliaHeightBase

/-! Change to this base and add exponents when multiplying charges. -/
namespace Ternary.MagnoliaHeight
open Cycle Lift
set_option maxHeartbeats 20120000
set_option maxRecDepth 20126

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat}
open KolkwitziaBlend
open MagnoliaSize

theorem to_base (a n : Nat) : 2^n ≤ floorBase a ^ n :=
  Nat.pow_le_pow_left (dominates a).1 n

theorem price_mul {u v : Nat} (e : u≤A^a) (h : v≤A^b) : u*v≤A^(a+b) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul e h

end Ternary.MagnoliaHeight
