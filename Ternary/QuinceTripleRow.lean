import Ternary.QuinceTripleTable

/-! A signed square for a row with at most three matches. -/
namespace Ternary.QuinceTriple
open Cycle Lift
set_option maxHeartbeats 24450000
set_option maxRecDepth 24456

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
def energy (e : Colors d) (b : Box d) := dist (width e b) (misses e b)^2

theorem row (v : size e b≤3) :
    size e b+2*spill e b=energy e b+2*mixed e b :=
  table (k:=width e b) (l:=misses e b) v

end Ternary.QuinceTriple
