import Ternary.QuinceLimitSign

/-! Converting a favorable sign into a quantitative result. -/
namespace Ternary.QuinceLimit
open Cycle Lift
set_option maxHeartbeats 24480000
set_option maxRecDepth 24486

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
theorem convert (h : Double L) (b : extras L e≤crosses L e) :
    cap d*2^d+reward d≤cap d*L.length := by
  have u : 2^d+half L e≤L.length := by
    simpa only [Nat.add_zero] using transfer h (s:=0) b
  have q := Nat.mul_le_mul_left (cap d) u
  rw [Nat.mul_add] at q
  exact Nat.le_trans (Nat.add_le_add_left (QuinceValues.reserve h e) _) q

end Ternary.QuinceLimit
