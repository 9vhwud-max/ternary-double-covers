import Ternary.QuinceDefectOne

/-! Distance of a short pair list from the center. -/
namespace Ternary.QuinceGap
open Cycle Lift
set_option maxHeartbeats 24420000
set_option maxRecDepth 24426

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
theorem large (p : pairs b≤1) :
    d^2≤PulsatillaOffset.error e b := by
  have v : d≤dist (d+2) (2*pairs b) := by
    unfold dist
    omega
  exact Nat.le_trans (Nat.pow_le_pow_left v 2) (Nat.le_add_right _ _)

end Ternary.QuinceGap
