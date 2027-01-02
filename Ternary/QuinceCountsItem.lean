import Ternary.QuinceIncludeFlag

/-! Two accounts attached to each box. -/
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
def spill (e : Colors d) (b : Box d) := excess (width e b) (misses e b)
def mixed (e : Colors d) (b : Box d) := mixer (width e b) (misses e b)

theorem item (e : Colors d) (b : Box d) :
    ordinary e b+fuel e b+2*mixed e b=2+2*spill e b := by
  rw [both]
  exact flag _ _

end Ternary.QuinceCounts
