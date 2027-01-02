import Ternary.QuinceEvenParity

/-! The all-selected query reads the total pair count. -/
namespace Ternary.QuinceDefect
open Cycle Lift
set_option maxHeartbeats 24410000
set_option maxRecDepth 24416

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
def top (d : Nat) : Bits d := fun _ => true

theorem all (b : Box d) : PulsatillaFuse.steps (top d) b=pairs b := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [PulsatillaFuse.edges,PulsatillaRisk.pair]
    change isPair b.1+PulsatillaFuse.steps (top d) b.2=_
    rw [ih,Nat.add_comm]

end Ternary.QuinceDefect
