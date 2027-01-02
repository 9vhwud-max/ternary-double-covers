import Ternary.MagnoliaRoundingReverse

/-! Every positive shortfall at an even mark count picks an index. -/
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

theorem pinpoint (hn : n%2=0) (lo : b<n) (hi : n<anchor b+1+2*K) :
    ∃ i, i<K ∧ n=level b K i ∧ anchor b+1+2*K=n+2*(i+1) := by
  have e := bounds b
  refine ⟨(anchor b+1+2*K-n)/2-1,?_⟩
  unfold level
  omega

end Ternary.MagnoliaRounding
