import Ternary.MagnoliaRoundingLocate

/-! Retain both the small levels and the excess beyond the upper edge. -/
namespace Ternary.MagnoliaCompact
open Cycle Lift
set_option maxHeartbeats 20350000
set_option maxRecDepth 20356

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

def price (b K : Nat) := anchor b+1+2*K

noncomputable def slot (L : List (Box d)) (b K i : Nat) (v : Window d) :=
  test (countAt L v=level b K i)

noncomputable def rest (L : List (Box d)) (b K : Nat) (v : Window d) :=
  countAt L v-price b K*overAt L b v

theorem low {v : Window d} (e : countAt L v≤b) (K : Nat) :
    rest L b K v=countAt L v := by
  rw [rest,overAt,no (Nat.not_lt_of_ge e),Nat.mul_zero,Nat.sub_zero]

end Ternary.MagnoliaCompact
