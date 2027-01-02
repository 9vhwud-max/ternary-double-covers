import Ternary.MagnoliaTrunkWidth

/-! Build a discrete triangle of increasing even weights. -/
namespace Ternary.MagnoliaDensities
open Cycle Lift
set_option maxHeartbeats 20320000
set_option maxRecDepth 20326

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

def triangle : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | k+1,f => triangle k f+2*(k+1)*f k

theorem last (k : Nat) (f : Nat → Nat) :
    triangle (k+1) f=triangle k f+2*(k+1)*f k := rfl

end Ternary.MagnoliaDensities
