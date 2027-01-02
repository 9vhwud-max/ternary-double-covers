import Ternary.QuinceWideCases

/-! Carrying the quadratic penalty through the exchange. -/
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
def bonus (d : Nat) := 2*2^d*(d+4)

theorem budget (h : Double L) (e : Colors d) :
    2*bonus d+loss L e≤2*(cap d)*half L e := by
  have q := PulsatillaCredit.moment h e
  rw [(identity h e).1] at q
  unfold bonus
  grind

end Ternary.QuinceSlack
