import Ternary.QuinceOrderIdentity

/-! All masks of size at most three are friendly. -/
namespace Ternary.QuinceOrder
open Cycle Lift
set_option maxHeartbeats 24490000
set_option maxRecDepth 24496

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
open QuinceQuadratic
open QuinceGram
open QuinceLimit
theorem center (w : AtMost L e 3) : Good L e := fun b p => Or.inl (w b p)

theorem polar (h : Double L) (g : Good L e) (a : norm L e≤trace L e) :
    cap d*2^d+reward d≤cap d*L.length :=
  QuinceLimit.convert h (sign g a)

end Ternary.QuinceOrder
