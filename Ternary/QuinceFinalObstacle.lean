import Ternary.QuinceIntervalBounds

/-! A necessary covariance gap under a unit deficit. -/
namespace Ternary.QuinceFinal
open Cycle Lift
set_option maxHeartbeats 24510000
set_option maxRecDepth 24516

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
open QuinceInterval
theorem obstacle (h : Double L) (g : Good L e) (v : L.length≤2^d) :
    cap d*(trace L e+2*(2^d-L.length))+2*reward d≤cap d*norm L e := by
  have j := window h g
  rw [(identity h e).1] at j
  have a : trace L e+2*(2^d-L.length)+2*half L e≤norm L e := by omega
  have t := Nat.mul_le_mul_left (cap d) a
  rw [Nat.mul_add (cap d) _ (2*half L e),Nat.mul_left_comm (cap d) 2 (half L e)] at t
  exact Nat.le_trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left 2 (QuinceValues.reserve h e)) _) t

end Ternary.QuinceFinal
