import Ternary.QuinceValuesWhole

/-! Four small mask sizes in one identity. -/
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
theorem table {k l : Nat} (h : k+l≤3) :
    k+l+2*excess k l=dist k l^2+2*mixer k l := by
  have r : ∀ i j : Fin 4, i.val+j.val≤3 →
      i.val+j.val+2*excess i.val j.val=dist i.val j.val^2+2*mixer i.val j.val := by
    decide
  exact r ⟨k,by omega⟩ ⟨l,by omega⟩ h

end Ternary.QuinceTriple
