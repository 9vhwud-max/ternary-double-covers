import Ternary.MagnoliaSpreadMaximum

/-! Locate the least even integer strictly above the proposed cap. -/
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

def anchor (b : Nat) := 2*(b/2)+1
def width (b A : Nat) := A-anchor b

theorem bounds (b : Nat) : b≤anchor b ∧ anchor b≤b+1 ∧ anchor b%2=1 := by
  unfold anchor
  omega

end Ternary.MagnoliaTrunk
