import Ternary.QuinceWeightMatch

/-! Two disjoint kinds of matches. -/
namespace Ternary.QuinceWeight
open Cycle Lift
set_option maxHeartbeats 24280000
set_option maxRecDepth 24286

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
def size (e : Colors d) (b : Box d) := width e b+misses e b

theorem size_le (e : Colors d) (b : Box d) : size e b≤d :=
  Nat.le_trans (Nat.add_le_add_left (match_le e b) _) (PulsatillaMatch.width_le e b)

end Ternary.QuinceWeight
