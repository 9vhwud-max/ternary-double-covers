import Ternary.QuinceCountTally

/-! Counting every ordinary incidence once. -/
namespace Ternary.QuinceTrace
open Cycle Lift
set_option maxHeartbeats 24270000
set_option maxRecDepth 24276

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
theorem exchange (L : List (Box d)) (e : Colors d) :
    area (fun u => total L (fun b => face e b u))=total L (ordinary e) := by
  induction L with
  | nil => simp [Marshjay.const]
  | cons b L ih =>
    simp only [total_cons,Marshjay.add,product,ih]

end Ternary.QuinceTrace
