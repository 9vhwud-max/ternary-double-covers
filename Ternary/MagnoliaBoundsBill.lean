import Ternary.MagnoliaCompactWindow

/-! Sum the complete triangular payment over all windows. -/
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

noncomputable def freq (L : List (Box d)) (b K i : Nat) :=
  Brant.tally (slot L b K i)

noncomputable def reserve (L : List (Box d)) (b K : Nat) :=
  Brant.tally (rest L b K)

theorem bill (h : Double L) (b K : Nat) :
    price b K*above L b+reserve L b K ≤ mass L+triangle K (freq L b K) := by
  have e := census_mono 1 1 (window_pay h b K)
  change Brant.tally _ ≤ Brant.tally _ at e
  rw [Brant.tally_add,Brant.tally_mul,Brant.tally_add,interchange K (slot L b K)] at e
  exact e

end Ternary.MagnoliaBounds
