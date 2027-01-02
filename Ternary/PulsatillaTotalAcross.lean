import Ternary.PulsatillaTotalRead

/-! Swapping the negative letter pays one of two alternatives. -/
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
theorem across (v a : Fin 3) (h : a≠v) :
    (localRead v true false (.omitOne a)=2 ∧ localRead v true true (.omitOne a)=4) ∨
    (localRead v true false (.omitOne a)=4 ∧ localRead v true true (.omitOne a)=2) := by
  revert v a; decide

theorem fixed (v : Fin 3) (o : Bool) :
    localRead v true o (.omitOne v)=4 := by
  revert v o; decide

end Ternary.PulsatillaTotal
