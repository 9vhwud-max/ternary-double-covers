import Ternary.QuinceVertexWeight

/-! Reading one side at an ordinary vertex. -/
namespace Ternary.QuinceOrdinary
open Cycle Lift
set_option maxHeartbeats 24250000
set_option maxRecDepth 24256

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
def face (e : Colors d) (b : Box d) (u : Bits d) := hit b (vertex e u)

theorem part (e : Colors (d+1)) (b : Box (d+1)) (j : Bool) (u : Bits d) :
    face e b (grow j u)=b.1.hit (alt (e 0) j)*face (cut e) b.2 u := by
  rw [face,point]
  rfl

end Ternary.QuinceOrdinary
