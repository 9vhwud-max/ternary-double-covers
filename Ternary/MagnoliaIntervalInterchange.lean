import Ternary.MagnoliaDensitiesAt

/-! Interchange a triangular price and the window census. -/
namespace Ternary.MagnoliaInterval
open Cycle Lift
set_option maxHeartbeats 20330000
set_option maxRecDepth 20336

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

theorem interchange (K : Nat) (f : Nat → Weight d) :
    Brant.tally (fun v => triangle K (fun i => f i v)) =
    triangle K (fun i => Brant.tally (f i)) := by
  induction K with
  | zero => simp [triangle,Brant.tally,census_const]
  | succ k ih => simp only [last,Brant.tally_add,Brant.tally_mul,ih]

end Ternary.MagnoliaInterval
