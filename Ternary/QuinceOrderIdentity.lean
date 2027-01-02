import Ternary.QuinceLimitConvert

/-! Joint surplus from ordinary and directed incidence. -/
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
theorem signed (h : Double L) (w : AtMost L e 3) :
    2*L.length+norm L e=2*2^d+reservoir L e+trace L e := by
  have r := twice h e
  have t := gram w
  omega

end Ternary.QuinceOrder
