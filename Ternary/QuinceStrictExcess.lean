import Ternary.QuinceFinalLimit

/-! An exponential surplus for all thin references. -/
namespace Ternary.QuinceStrict
open Cycle Lift
set_option maxHeartbeats 24520000
set_option maxRecDepth 24526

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
open QuinceOrder
open QuinceInterval
open QuinceFinal
theorem thin_margin (h : Double L) (w : AtMost L e 1) :
    cap d*2^d+reward d≤cap d*L.length := by
  obtain ⟨u,v⟩ := thin_zero w
  exact QuinceLimit.convert h (e:=e) (by omega)

end Ternary.QuinceStrict
