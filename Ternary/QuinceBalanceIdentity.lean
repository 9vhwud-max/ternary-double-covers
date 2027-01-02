import Ternary.QuinceBalanceTwice

/-! Evenness and the half-weight identity. -/
namespace Ternary.QuinceBalance
open Cycle Lift
set_option maxHeartbeats 24340000
set_option maxRecDepth 24346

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
def half (L : List (Box d)) (e : Colors d) := reservoir L e/2

theorem identity (h : Double L) (e : Colors d) :
    reservoir L e=2*half L e ∧
    2^d+half L e+crosses L e=L.length+extras L e := by
  have a := twice h e
  unfold half
  omega

end Ternary.QuinceBalance
