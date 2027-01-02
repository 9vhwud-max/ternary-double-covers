import Ternary.MagnoliaTailCommon

/-! Keep the cheaper budget when selecting from a dyadic tail. -/
namespace Ternary.MagnoliaTail
open Cycle Lift
set_option maxHeartbeats 20400000
set_option maxRecDepth 20406

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat} {L : List (Box d)}
open MagnoliaSize MagnoliaHeight MagnoliaTotal MagnoliaMajorant MagnoliaSetup
open MagnoliaTicket
open MagnoliaPayment
open MagnoliaBudget
open MagnoliaCover
open MagnoliaSpread
variable {K i j t u : Nat}
open MagnoliaTrunk
open MagnoliaDensities
open MagnoliaInterval
open MagnoliaRounding
open MagnoliaCompact
open MagnoliaBounds
open MagnoliaMaximum
open MagnoliaSmall
open MagnoliaGeneral

theorem dyadic_common (h : Double L) (len : d*L.length≤a*2^d)
    (hr : 0<r) (large : height a (2^r)≤d) :
    Capture L (2^r-1) (height a (2^r)) := by
  have e := dyadic h hr len large
  have z := rank_lt r
  exact capture h (Nat.lt_of_lt_of_le (MagnoliaMajorant.positive _ _) large)
    (Nat.le_trans e (Nat.mul_le_mul_left _ (tail_le _ (by omega))))

end Ternary.MagnoliaTail
