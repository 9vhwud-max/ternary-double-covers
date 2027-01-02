import Ternary.MagnoliaBoundsBill

/-! Dominate the bill under a uniform bound for the selected frequencies. -/
namespace Ternary.MagnoliaBounds
open Cycle Lift
set_option maxHeartbeats 20360000
set_option maxRecDepth 20366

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

theorem bounded (h : Double L) (e : ∀ i, i<K → freq L b K i≤H) :
    price b K*above L b+reserve L b K ≤ mass L+K*(K+1)*H :=
  Nat.le_trans (bill h b K) (Nat.add_le_add_left (common_cap _ e) _)

end Ternary.MagnoliaBounds
