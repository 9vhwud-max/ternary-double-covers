import Ternary.QuinceMixedLoss

/-! A strict refinement using the terminal query. -/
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
def reward (d : Nat) := bonus d+d^2

theorem reserve (h : Double L) (e : Colors d) :
    reward d≤cap d*half L e := by
  have a := QuinceMixed.floor h e
  have t := budget h e
  rw [Nat.mul_assoc] at t
  unfold reward
  omega

end Ternary.QuinceValues
