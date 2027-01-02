import Ternary.MagnoliaSetupCost

/-! Obtain a quantitative mark tail for every dyadic threshold individually. -/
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

theorem dyadic {L : List (Box d)} (h : Double L) (hr : 0<r)
    (len : d*L.length≤a*2^d) (large : height a (2^r)≤d) :
    mass L ≤ height a (2^r)*tailCount L r := by
  have hd := Nat.lt_of_lt_of_le (positive _ _) large
  obtain ⟨E,F,v,b,t⟩ := MagnoliaTotal.costs hr a
  exact cost_cover h hd hr len v b t large

end Ternary.MagnoliaSetup
