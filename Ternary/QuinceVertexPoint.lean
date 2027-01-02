import Ternary.PulsatillaReserveSurplus

/-! Ordinary binary vertices opposite a reference. -/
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
def vertex : {d : Nat} → Colors d → Bits d → Point d
  | 0,_,_ => ()
  | _+1,e,u => (alt (e 0) (u 0),vertex (cut e) (cut u))

theorem point (e : Colors (d+1)) (j : Bool) (u : Bits d) :
    vertex e (grow j u)=(alt (e 0) j,vertex (cut e) u) := by
  have a : cut (grow j u)=u := funext (Marshjay.tail _ _)
  rw [vertex,Marshjay.start,a]

end Ternary.QuinceVertex
