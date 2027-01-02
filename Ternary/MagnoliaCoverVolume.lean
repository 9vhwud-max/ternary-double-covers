import Ternary.MagnoliaCoverArbitrary

/-! Substitute the exact expression for marked mass. -/
namespace Ternary.MagnoliaCover
open Cycle Lift
set_option maxHeartbeats 20290000
set_option maxRecDepth 20296

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat} {L : List (Box d)}
open MagnoliaSize MagnoliaHeight MagnoliaTotal MagnoliaMajorant MagnoliaSetup
open MagnoliaTicket
open MagnoliaPayment
open MagnoliaBudget

theorem volume (h : Double L) (len : d*L.length≤a*2^d)
    (hb : 0<b) (large : limitAt a b≤d) :
    2^d*L.length ≤ limitAt a b*above L b := by
  have hm : mass L=2^d*L.length := pure_count L
  rw [←hm]
  exact arbitrary h len hb large

end Ternary.MagnoliaCover
