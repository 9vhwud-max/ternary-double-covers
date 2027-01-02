import Ternary.QuinceTripleRow

/-! Larger masks with enough imbalance. -/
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
def Friendly (e : Colors d) (b : Box d) :=
  size e b≤3 ∨ (0<width e b*misses e b ∧ size e b≤energy e b+2)

theorem large_mixed (m : 0<width e b*misses e b) (g : size e b≤energy e b+2) :
    size e b+2*spill e b≤energy e b+2*mixed e b := by
  have v : width e b*misses e b≠0 := by omega
  simp only [spill,mixed,excess,mixer,v,↓reduceIte,Nat.mul_zero,Nat.add_zero,
    Nat.mul_one]
  exact g

end Ternary.QuinceQuadratic
