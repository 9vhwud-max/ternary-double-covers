import Ternary.QuinceSlackBudget

/-! The exact cost of a short cover. -/
namespace Ternary.QuinceSlack
open Cycle Lift
set_option maxHeartbeats 24360000
set_option maxRecDepth 24366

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
theorem demand (h : Double L) (e : Colors d) :
    2*cap d*(2^d+crosses L e)+2*bonus d+loss L e≤
      2*cap d*(L.length+extras L e) := by
  rw [←(identity h e).2,Nat.add_right_comm (2^d) (half L e),Nat.mul_add (2*cap d)
    (2^d+crosses L e)]
  have q := budget h e
  omega

end Ternary.QuinceSlack
