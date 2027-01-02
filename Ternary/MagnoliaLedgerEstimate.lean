import Ternary.MagnoliaLedgerWeight

/-! A polynomial upper bound for the total price exponent. -/
namespace Ternary.MagnoliaLedger
open Cycle Lift
set_option maxHeartbeats 20190000
set_option maxRecDepth 20196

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

theorem estimate (hr : 0<r) (E : Nat) :
    MagnoliaInvoice.charge r E ≤ 2*(2^r)^2*E+2*E^2+12*2^r :=
  Nat.add_le_add (Nat.add_le_add_right (weight_exp hr E) _) (size_bounds hr).2.2

end Ternary.MagnoliaLedger
