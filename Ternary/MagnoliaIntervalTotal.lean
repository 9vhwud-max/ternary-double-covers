import Ternary.MagnoliaIntervalInterchange

/-! Compute the triangular bill under a common cap. -/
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

theorem common_cap (f : Nat → Nat) (e : ∀ i, i<K → f i≤H) :
    triangle K f≤K*(K+1)*H := by
  induction K with
  | zero => simp [triangle]
  | succ k ih =>
    rw [last]
    have z := Nat.add_le_add (ih (fun i hi => e i (by omega)))
      (Nat.mul_le_mul_left (2*(k+1)) (e k (Nat.lt_succ_self k)))
    rw [← Nat.add_mul, ← Nat.add_mul,Nat.mul_comm (k+2)] at z
    exact z

end Ternary.MagnoliaInterval
