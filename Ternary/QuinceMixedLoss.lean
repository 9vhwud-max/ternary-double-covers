import Ternary.QuinceMixedSum

/-! Forced additional capacity at every reference. -/
namespace Ternary.QuinceMixed
open Cycle Lift
set_option maxHeartbeats 24430000
set_option maxRecDepth 24436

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
open QuincePair
open QuinceInclude
open QuinceCounts
open QuinceBalance
open QuinceWide
open QuinceSlack
open QuinceSupply
open QuinceDebt
open QuinceExchange
open PulsatillaMark (ticket)
open PulsatillaUpper (dist)
open QuinceEven
open QuinceDefect
open QuinceGap
theorem floor (h : Double L) (e : Colors d) : 2*d^2≤loss L e := by
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (PulsatillaMark.two h _ _))
    (QuinceMixed.sum L e)

end Ternary.QuinceMixed
