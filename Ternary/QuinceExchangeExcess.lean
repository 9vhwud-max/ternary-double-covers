import Ternary.QuinceExchangeTransfer

/-! A dimension dependent bonus without a safety assumption. -/
namespace Ternary.QuinceExchange
open Cycle Lift
set_option maxHeartbeats 24390000
set_option maxRecDepth 24396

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
theorem surplus (h : Double L) (b : extras L e≤crosses L e) :
    cap d*2^d+bonus d≤cap d*L.length := by
  have v : 2^d+half L e≤L.length := by
    simpa only [Nat.add_zero] using transfer h (s:=0) b
  have q := Nat.mul_le_mul_left (cap d) v
  rw [Nat.mul_add] at q
  exact Nat.le_trans (Nat.add_le_add_left (narrow h e) _) q

end Ternary.QuinceExchange
