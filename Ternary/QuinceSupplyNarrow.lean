import Ternary.QuinceSupplyPositive

/-! A sharper count at any favorable reference. -/
namespace Ternary.QuinceSupply
open Cycle Lift
set_option maxHeartbeats 24370000
set_option maxRecDepth 24376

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
theorem narrow (h : Double L) (e : Colors d) :
    bonus d≤cap d*half L e := by
  have u := budget h e
  rw [Nat.mul_assoc 2] at u
  omega

end Ternary.QuinceSupply
