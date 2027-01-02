import Ternary.QuinceCountsItem

/-! Summing opposite contributions before division. -/
namespace Ternary.QuinceCounts
open Cycle Lift
set_option maxHeartbeats 24330000
set_option maxRecDepth 24336

open Lower Chart
open Marshjay (Colors Bits cut grow area)
open Rainjay (alt)
variable {d n k p t : Nat} {e : Colors d} {u : Bits d}
variable {b : Box d} {L : List (Box d)} {s : Side} {v a : Fin 3}
variable {j o : Bool} {α : Type}
open PulsatillaMatch (width fuel pinned copies)
open PulsatillaOffset (cap)
open PulsatillaCredit (reservoir loss)
open QuinceVertex
open QuinceOrdinary
open QuinceCount
open QuinceTrace
open QuinceWeight
open QuinceMissing
open QuinceCopies
open QuincePair
open QuinceInclude
def extras (L : List (Box d)) (e : Colors d) := total L (spill e)
def crosses (L : List (Box d)) (e : Colors d) := total L (mixed e)

theorem ledger (L : List (Box d)) (e : Colors d) :
    total L (ordinary e)+reservoir L e+2*crosses L e=2*L.length+2*extras L e := by
  unfold reservoir crosses extras
  induction L with
  | nil => rfl
  | cons b L ih =>
    have t := item e b
    simp only [total_cons,List.length_cons]
    omega

end Ternary.QuinceCounts
