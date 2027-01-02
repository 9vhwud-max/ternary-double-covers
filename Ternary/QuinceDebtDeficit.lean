import Ternary.QuinceDebtShort

/-! An explicit lower bound on their additional cost. -/
namespace Ternary.QuinceDebt
open Cycle Lift
set_option maxHeartbeats 24380000
set_option maxRecDepth 24386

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
theorem deficit (h : Double L) (e : Colors d) (v : L.length≤2^d) :
    cap d*((2^d-L.length)+crosses L e)+bonus d≤cap d*extras L e := by
  have z := (identity h e).2
  have k : extras L e=(2^d-L.length)+crosses L e+half L e := by omega
  rw [k,Nat.mul_add (cap d) _ (half L e)]
  exact Nat.add_le_add_left (narrow h e) _

end Ternary.QuinceDebt
