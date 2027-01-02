import Ternary.QuinceValuesReserve

/-! The full comparison with arbitrary premium and mixed terms. -/
namespace Ternary.QuinceValues
open Cycle Lift
set_option maxHeartbeats 24440000
set_option maxRecDepth 24446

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
open QuinceMixed
theorem whole (h : Double L) (e : Colors d) :
    cap d*(2^d+crosses L e)+reward d≤cap d*(L.length+extras L e) := by
  rw [←(identity h e).2,Nat.add_right_comm (2^d) (half L e),Nat.mul_add (cap d)
    (2^d+crosses L e)]
  exact Nat.add_le_add_left (reserve h e) _

end Ternary.QuinceValues
