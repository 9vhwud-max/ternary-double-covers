import Ternary.MagnoliaSquareAbsorb

/-! Use the normalized order to majorize the complete price exponent. -/
namespace Ternary.MagnoliaSquare
open Cycle Lift
set_option maxHeartbeats 20200000
set_option maxRecDepth 20206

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

theorem normalized (hr : 0<r) (hE : 0<E) :
    MagnoliaInvoice.charge r E ≤ (4*(2^r)^2*E)^2 :=
  Nat.le_trans (estimate hr E) (absorb (Nat.pow_pos (by decide)) hE)

end Ternary.MagnoliaSquare
