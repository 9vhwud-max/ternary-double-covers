import Ternary.MagnoliaTrunkEdges

/-! Choose the support width so that the remaining coefficient cancels. -/
namespace Ternary.MagnoliaTrunk
open Cycle Lift
set_option maxHeartbeats 20310000
set_option maxRecDepth 20316

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat} {L : List (Box d)}
open MagnoliaSize MagnoliaHeight MagnoliaTotal MagnoliaMajorant MagnoliaSetup
open MagnoliaTicket
open MagnoliaPayment
open MagnoliaBudget
open MagnoliaCover
open MagnoliaSpread
variable {K i j t u : Nat}

theorem room (b A : Nat) : A≤anchor b+width b A := by
  unfold width
  omega

theorem edge (b A : Nat) : anchor b+width b A+width b A+1 =
    anchor b+1+2*width b A := by omega

end Ternary.MagnoliaTrunk
