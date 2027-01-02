import Ternary.MagnoliaTailDyadic

/-! Iterate a cap using twice the corresponding tail budget. -/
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

def rung (a : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => 2*limitAt a (rung a i)

theorem grow (a b : Nat) : b<limitAt a b := by
  have e : b<2^(10*b) := Nat.lt_of_lt_of_le (rank_lt b)
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [formula]
  exact Nat.lt_trans e (Nat.lt_of_lt_of_le (rank_lt _) (to_base a _))

theorem next (a i : Nat) : rung a i<rung a (i+1) := by
  have e := grow a (rung a i)
  rw [rung]
  omega

end Ternary.MagnoliaIndex
