import Ternary.MagnoliaCoverVolume

/-! A pointwise cap implies a zero tail. -/
namespace Ternary.MagnoliaSpread
open Cycle Lift
set_option maxHeartbeats 20300000
set_option maxRecDepth 20306

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat} {L : List (Box d)}
open MagnoliaSize MagnoliaHeight MagnoliaTotal MagnoliaMajorant MagnoliaSetup
open MagnoliaTicket
open MagnoliaPayment
open MagnoliaBudget
open MagnoliaCover

theorem vanish (cap : ∀ v, countAt L v≤b) : above L b=0 := by
  have e (v : Window d) : overAt L b v=0 := no (Nat.not_lt_of_ge (cap v))
  simp only [above,Brant.tally,funext e,census_const,Nat.zero_mul]

end Ternary.MagnoliaSpread
