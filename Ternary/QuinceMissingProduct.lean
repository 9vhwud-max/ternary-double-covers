import Ternary.QuinceMissingSide

/-! A closed formula for the ordinary weight. -/
namespace Ternary.QuinceMissing
open Cycle Lift
set_option maxHeartbeats 24290000
set_option maxRecDepth 24296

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
theorem low (e : Colors d) (b : Box d) : ordinary e b=feed (width e b) (misses e b) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [ordinary,width,misses,ih,side]

end Ternary.QuinceMissing
