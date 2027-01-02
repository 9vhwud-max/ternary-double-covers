import Ternary.MagnoliaDensitiesTriangle

/-! A term in the triangle can pay its entire assigned weight. -/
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

theorem at_le (f : Nat → Nat) (e : i<K) :
    2*(i+1)*f i ≤ triangle K f := by
  induction K with
  | zero => contradiction
  | succ k ih =>
    rw [last]
    by_cases h : i=k
    · rw [h]; exact Nat.le_add_left _ _
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

end Ternary.MagnoliaDensities
