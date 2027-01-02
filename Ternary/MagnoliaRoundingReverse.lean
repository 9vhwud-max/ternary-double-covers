import Ternary.MagnoliaIntervalTotal

/-! Price the missing even gap in reverse order. -/
namespace Ternary.MagnoliaRounding
open Cycle Lift
set_option maxHeartbeats 20340000
set_option maxRecDepth 20346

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

def level (b K i : Nat) := anchor b+1+2*(K-1-i)

theorem in_range (b : Nat) (hi : i<K) :
    b<level b K i ∧ level b K i≤anchor b+2*K-1 ∧ level b K i%2=0 := by
  have e := bounds b
  unfold level
  omega

end Ternary.MagnoliaRounding
