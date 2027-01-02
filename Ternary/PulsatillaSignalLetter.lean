import Ternary.MaskSplitSparse

/-! Two oriented tests at a selected coordinate. -/
namespace Ternary.PulsatillaSignal
open Cycle Lift
set_option maxHeartbeats 23860000
set_option maxRecDepth 23866

open Lower Chart
open Marshjay (Colors Bits cut grow area)
open Rainjay (alt)
variable {d n k p t : Nat} {e : Colors d} {u : Bits d}
variable {b : Box d} {L : List (Box d)} {s : Side} {v a : Fin 3}
variable {j o : Bool} {α : Type}
def token (v : Fin 3) (j o : Bool) (a : Fin 3) : Nat :=
  if j then (if a=alt v o then 3 else 1) else if a=v then 1 else 0

def dot (v : Fin 3) (j o : Bool) (f : Fin 3 → Nat) :=
  sum3 (fun a => token v j o a * f a)

theorem letter (v : Fin 3) (j o : Bool) :
    token v j o v=1 ∧ token v j o (alt v o)=(if j then 3 else 0) := by
  revert v j o
  decide

end Ternary.PulsatillaSignal
