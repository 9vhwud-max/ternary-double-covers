import Ternary.PulsatillaSignalMass

/-! The scalar on an individual side. -/
namespace Ternary.PulsatillaTotal
open Cycle Lift
set_option maxHeartbeats 23870000
set_option maxRecDepth 23876

open Lower Chart
open Marshjay (Colors Bits cut grow area)
open Rainjay (alt)
variable {d n k p t : Nat} {e : Colors d} {u : Bits d}
variable {b : Box d} {L : List (Box d)} {s : Side} {v a : Fin 3}
variable {j o : Bool} {α : Type}
open PulsatillaSignal
def localRead (v : Fin 3) (j o : Bool) (s : Side) :=
  dot v j o s.hit

theorem plain (v : Fin 3) (o : Bool) (s : Side) :
    localRead v false o s=s.hit v := by
  cases s with
  | one a | omitOne a => revert v o a; decide

end Ternary.PulsatillaTotal
