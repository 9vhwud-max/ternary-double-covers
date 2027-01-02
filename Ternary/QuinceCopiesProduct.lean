import Ternary.QuinceCopiesSide

/-! The high weight is the reversed low formula. -/
namespace Ternary.QuinceCopies
open Cycle Lift
set_option maxHeartbeats 24300000
set_option maxRecDepth 24306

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
theorem high (e : Colors d) (b : Box d) : fuel e b=feed (misses e b) (width e b) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [fuel,width,misses,ih,QuinceCopies.side]

end Ternary.QuinceCopies
