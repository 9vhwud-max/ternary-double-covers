import Ternary.QuinceCountProduct

/-! All binary vertices have their exact multiplicity. -/
namespace Ternary.QuinceCount
open Cycle Lift
set_option maxHeartbeats 24260000
set_option maxRecDepth 24266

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
theorem tally (h : Double L) (e : Colors d) (u : Bits d) :
    total L (fun b => face e b u)=2 :=
  h (vertex e u)

end Ternary.QuinceCount
