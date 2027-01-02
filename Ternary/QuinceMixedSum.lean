import Ternary.QuinceGapPay

/-! Tallies of the top query and the loss. -/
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
theorem sum (L : List (Box d)) (e : Colors d) :
    d^2*total L (ticket e (top d))≤loss L e := by
  unfold loss
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [total_cons,total_cons,Nat.mul_add]
    exact Nat.add_le_add (pay _ _) ih

end Ternary.QuinceMixed
