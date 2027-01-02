import Ternary.MagnoliaMajorantBase

/-! A common budget that fits the dimension pays the fixed cost. -/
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

theorem enough {J T p : Nat} (e : 2*J*T≤A) (h : A≤d) : 2*J*T≤5^p*d :=
  Nat.le_trans (Nat.le_trans e h) (Nat.le_mul_of_pos_left d (Nat.pow_pos (by decide)))

end Ternary.MagnoliaStructure
