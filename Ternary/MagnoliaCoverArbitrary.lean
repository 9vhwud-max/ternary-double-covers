import Ternary.MagnoliaBudgetRound

/-! A bound uniform in all eligible multiplicities, without a cap. -/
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

theorem arbitrary (h : Double L) (len : d*L.length≤a*2^d)
    (hb : 0<b) (large : limitAt a b≤d) :
    mass L ≤ limitAt a b*above L b := by
  obtain ⟨r,hr,z,e⟩ := MagnoliaPayment.round hb
  have m := Nat.le_trans (MagnoliaMajorant.monotone a e) large
  exact Nat.le_trans (dyadic h hr len m) (charge_le a e L z)

end Ternary.MagnoliaCover
