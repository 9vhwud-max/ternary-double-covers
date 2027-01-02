import Ternary.MagnoliaMaximumEliminate

/-! Use an actual maximal frequency in the finite range. -/
namespace Ternary.MagnoliaMaximum
open Cycle Lift
set_option maxHeartbeats 20370000
set_option maxRecDepth 20376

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

noncomputable def best (L : List (Box d)) (b K : Nat) :=
  peak (List.range K) (freq L b K)

theorem best_bill (h : Double L) (len : mass L≤A*above L b) :
    (width b A+1)*above L b+reserve L b (width b A) ≤
    width b A*(width b A+1)*best L b (width b A) := by
  apply eliminate len
  exact bounded h (fun _ e => peak_le _ (List.mem_range.mpr e))

end Ternary.MagnoliaMaximum
