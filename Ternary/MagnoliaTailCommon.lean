import Ternary.MagnoliaGeneralSelect

/-! Choose a common bounded even multiplicity above an arbitrary cap. -/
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

theorem common (h : Double L) (len : d*L.length≤a*2^d)
    (hb : 0<b) (large : limitAt a b≤d) :
    Capture L b (limitAt a b) :=
  capture h (Nat.lt_of_lt_of_le (limit_pos _ _) large) (arbitrary h len hb large)

end Ternary.MagnoliaTail
