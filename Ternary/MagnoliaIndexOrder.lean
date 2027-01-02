import Ternary.MagnoliaIndexLadder

/-! Bound all preceding rungs by a single dimension threshold. -/
namespace Ternary.MagnoliaIndex
open Cycle Lift
set_option maxHeartbeats 20410000
set_option maxRecDepth 20416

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
open MagnoliaTail

theorem ordered (a : Nat) (hi : i≤j) : rung a i≤rung a j := by
  induction hi with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (next _ _))

theorem starts (a i : Nat) : 0<rung a i :=
  ordered a (Nat.zero_le i)

end Ternary.MagnoliaIndex
