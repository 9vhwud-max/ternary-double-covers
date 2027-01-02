import Ternary.QuinceIntervalWindow

/-! The resulting necessary energy interval. -/
namespace Ternary.QuinceInterval
open Cycle Lift
set_option maxHeartbeats 24500000
set_option maxRecDepth 24506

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
open QuinceValues
open QuinceTriple
open QuinceQuadratic
open QuinceGram
open QuinceLimit
open QuinceOrder
theorem interval (h : Double L) (g : Good L e) :
    cap d*(2*2^d+trace L e)+2*reward d≤cap d*(2*L.length+norm L e) := by
  have f := window h g
  rw [(identity h e).1,Nat.add_right_comm] at f
  have t := Nat.mul_le_mul_left (cap d) f
  rw [Nat.mul_add (cap d) (2*2^d+trace L e),Nat.mul_left_comm (cap d) 2 (half L e)] at t
  exact Nat.le_trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left 2 (QuinceValues.reserve h e)) _) t

end Ternary.QuinceInterval
