import Ternary.QuinceVertexPoint

/-! Number of ordinary alternatives on a side. -/
namespace Ternary.QuinceVertex
open Cycle Lift
set_option maxHeartbeats 24240000
set_option maxRecDepth 24246

open Lower Chart
open Marshjay (Colors Bits cut grow area)
open Rainjay (alt)
variable {d n k p t : Nat} {e : Colors d} {u : Bits d}
variable {b : Box d} {L : List (Box d)} {s : Side} {v a : Fin 3}
variable {j o : Bool} {α : Type}
open PulsatillaMatch (width fuel pinned copies)
open PulsatillaOffset (cap)
open PulsatillaCredit (reservoir loss)
def ways (v : Fin 3) : Side → Nat
  | .one a => if v=a then 0 else 1
  | .omitOne a => if v=a then 2 else 1

theorem weight (v : Fin 3) (s : Side) :
    s.hit (alt v false)+s.hit (alt v true)=ways v s := by
  cases s with
  | one a | omitOne a => revert v a; decide

end Ternary.QuinceVertex
