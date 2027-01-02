import Ternary.QuinceQuadraticMixed

/-! A common quadratic bound on both classes. -/
namespace Ternary.QuinceQuadratic
open Cycle Lift
set_option maxHeartbeats 24460000
set_option maxRecDepth 24466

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
theorem point (f : Friendly e b) :
    size e b+2*spill e b≤energy e b+2*mixed e b := by
  rcases f with a | ⟨a,c⟩
  · exact Nat.le_of_eq (row a)
  exact large_mixed a c

end Ternary.QuinceQuadratic
