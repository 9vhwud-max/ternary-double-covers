import Ternary.MagnoliaShareBoth

/-! Combine the weight and table bounds in a single certificate. -/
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

def stamp (r E : Nat) := (r+3)*(r*E)+2*E^2

theorem stamp_bound (hr : 0<r) (a E : Nat) :
    KolkwitziaReady.invoice r E (LantanaShapes.budget 2 E) a ≤ floorBase a ^ stamp r E :=
  price_mul (price_weight hr a E) (palette_fee a E)

end Ternary.MagnoliaShare
