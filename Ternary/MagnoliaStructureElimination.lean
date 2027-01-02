import Ternary.MagnoliaStructureAbsorption

/-! Force a tail count when both charges fit the same budget. -/
namespace Ternary.MagnoliaStructure
open Cycle Lift
set_option maxHeartbeats 20240000
set_option maxRecDepth 20246

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat}
open KolkwitziaBlend
open MagnoliaSize
open MagnoliaHeight
open MagnoliaWeights
open MagnoliaTariff
open MagnoliaFee
open MagnoliaPairs
open MagnoliaShare
open MagnoliaInvoice
open MagnoliaLedger
open MagnoliaSquare
open MagnoliaMerge
open MagnoliaTotal
open MagnoliaMajorant

theorem eliminate {J U p : Nat} (e : 5^p*M≤2*J*U*H) (h : 2*J*U≤A) :
    M≤A*H :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<5)))
    (Nat.le_trans e (Nat.mul_le_mul_right H h))

end Ternary.MagnoliaStructure
