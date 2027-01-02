import Ternary.QuinceCopiesProduct

/-! Combining opposite tests on the same occurrence. -/
namespace Ternary.QuincePair
open Cycle Lift
set_option maxHeartbeats 24310000
set_option maxRecDepth 24316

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
def gross (k l : Nat) := feed k l+feed l k

theorem both (e : Colors d) (b : Box d) :
    ordinary e b+fuel e b=gross (width e b) (misses e b) := by
  rw [low,high]
  rfl

end Ternary.QuincePair
