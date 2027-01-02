import Ternary.MagnoliaPairsTail

/-! Two common-base charges for a fixed row threshold. -/
namespace Ternary.MagnoliaShare
open Cycle Lift
set_option maxHeartbeats 20170000
set_option maxRecDepth 20176

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat}
open KolkwitziaBlend
open MagnoliaSize
open MagnoliaHeight
open MagnoliaWeights
open MagnoliaTariff
open MagnoliaFee
open MagnoliaPairs

theorem both (a r : Nat) :
    2*Dotterel.fee (2*r) ≤ floorBase a^(7*r+5) ∧
    2*4^(2*r) ≤ floorBase a^(7*r+5) :=
  ⟨Nat.le_trans (fee_power r) (to_base a _),Nat.le_trans (tail_power r) (to_base a _)⟩

end Ternary.MagnoliaShare
