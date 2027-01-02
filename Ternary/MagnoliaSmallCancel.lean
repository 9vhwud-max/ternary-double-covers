import Ternary.MagnoliaMaximumPeak

/-! Obtain a frequency bound even when the chosen width vanishes. -/
namespace Ternary.MagnoliaSmall
open Cycle Lift
set_option maxHeartbeats 20380000
set_option maxRecDepth 20386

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

theorem peak_bound (h : Double L) (len : mass L≤A*above L b) :
    above L b ≤ width b A * best L b (width b A) := by
  have e := Nat.le_trans (Nat.le_add_right _ _) (best_bill h len)
  rw [Nat.mul_comm (width b A),Nat.mul_assoc] at e
  exact Nat.le_of_mul_le_mul_left e (Nat.succ_pos _)

end Ternary.MagnoliaSmall
