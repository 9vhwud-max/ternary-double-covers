import Ternary.MagnoliaPaymentRound

/-! A dimension threshold with no rounding operation. -/
namespace Ternary.MagnoliaBudget
open Cycle Lift
set_option maxHeartbeats 20280000
set_option maxRecDepth 20286

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat} {L : List (Box d)}
open MagnoliaSize MagnoliaHeight MagnoliaTotal MagnoliaMajorant MagnoliaSetup
open MagnoliaTicket
open MagnoliaPayment

def limitAt (a b : Nat) := height a (2*b)

theorem formula (a b : Nat) : limitAt a b = (max 2 a) ^ (2^(10*b)) := by
  rw [limitAt,MagnoliaTotal.height,show 5*(2*b)=10*b by omega]
  rfl

theorem limit_pos (a b : Nat) : 0<limitAt a b := MagnoliaMajorant.positive _ _

end Ternary.MagnoliaBudget
