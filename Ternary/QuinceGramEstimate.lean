import Ternary.QuinceQuadraticPoint

/-! Summing the signed square costs. -/
namespace Ternary.QuinceGram
open Cycle Lift
set_option maxHeartbeats 24470000
set_option maxRecDepth 24476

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
def trace (L : List (Box d)) (e : Colors d) := total L (size e)
def norm (L : List (Box d)) (e : Colors d) := total L (energy e)
def Good (L : List (Box d)) (e : Colors d) := ∀ b∈L, Friendly e b

theorem estimate (h : Good L e) :
    trace L e+2*extras L e≤norm L e+2*crosses L e := by
  unfold trace norm extras crosses
  induction L with
  | nil => exact Nat.le_refl 0
  | cons b L ih =>
    have v := ih (fun c m => h c (List.mem_cons_of_mem _ m))
    have p := QuinceQuadratic.point (h b (by simp))
    simp only [total_cons]
    omega

end Ternary.QuinceGram
