import Ternary.MagnoliaTicketThreshold

/-! A dyadic tail above the threshold contributes to this count. -/
namespace Ternary.MagnoliaTicket
open Cycle Lift
set_option maxHeartbeats 20260000
set_option maxRecDepth 20266

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat} {L : List (Box d)}
open MagnoliaSize MagnoliaHeight MagnoliaTotal MagnoliaMajorant MagnoliaSetup

theorem tail_le (L : List (Box d)) (e : b<2^r) :
    tailCount L r ≤ above L b :=
  census_mono 1 1 (ticket_le L e)

end Ternary.MagnoliaTicket
