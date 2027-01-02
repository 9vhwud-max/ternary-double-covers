import Ternary.MagnoliaSizeRank

/-! A common base for the length and the binary factors. -/
namespace Ternary.MagnoliaHeight
open Cycle Lift
set_option maxHeartbeats 20120000
set_option maxRecDepth 20126

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat}
open KolkwitziaBlend
open MagnoliaSize

def floorBase (a : Nat) := max 2 a

theorem dominates (a : Nat) : 2≤floorBase a ∧ a≤floorBase a :=
  ⟨Nat.le_max_left _ _,Nat.le_max_right _ _⟩

theorem base_pos (a : Nat) : 0<floorBase a := Nat.lt_of_lt_of_le (by decide) (dominates a).1

end Ternary.MagnoliaHeight
