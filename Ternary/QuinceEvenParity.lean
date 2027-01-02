import Ternary.QuinceEvenThin

/-! Exact conversion of high weight into surplus. -/
namespace Ternary.QuinceEven
open Cycle Lift
set_option maxHeartbeats 24400000
set_option maxRecDepth 24406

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
theorem parity (h : Double L) (w : AtMost L e 1) :
    2*L.length=2*2^d+reservoir L e := by
  have τ := twice h e
  obtain ⟨a,b⟩ := thin_zero w
  omega

end Ternary.QuinceEven
