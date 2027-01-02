import Ternary.MagnoliaStructureElimination

/-! Apply the cover transfer at an arbitrary common cost. -/
namespace Ternary.MagnoliaSetup
open Cycle Lift
set_option maxHeartbeats 20250000
set_option maxRecDepth 20256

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
open MagnoliaStructure

theorem cost_cover {L : List (Box d)} (h : Double L) (hd : 0<d) (hr : 0<r)
    (len : d*L.length≤a*2^d) (v : Rule r E F)
    (fixed : 2*KolkwitziaReady.invoice r E F a*Dotterel.fee (2*r) ≤ A)
    (tail : 2*KolkwitziaReady.invoice r E F a*4^(2*r) ≤ A) (large : A≤d) :
    mass L ≤ A*tailCount L r :=
  eliminate (KolkwitziaForce.forced_mass v h hd hr len
    (MagnoliaStructure.enough fixed large)) tail

end Ternary.MagnoliaSetup
