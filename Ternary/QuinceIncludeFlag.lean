import Ternary.QuinceIncludeRate

/-! Charging a mixed mask one unit. -/
namespace Ternary.QuinceInclude
open Cycle Lift
set_option maxHeartbeats 24320000
set_option maxRecDepth 24326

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
def excess (k l : Nat) := if k*l=0 then rate (k+l) else 0
def mixer (k l : Nat) := if k*l=0 then 0 else 1

theorem flag (k l : Nat) :
    gross k l+2*mixer k l=2+2*excess k l := by
  rw [kinds]
  by_cases h : k+l=0
  · have a : k=0 := by omega
    have b : l=0 := by omega
    subst k l
    decide
  by_cases u : k*l=0
  · simp only [mixer,excess,h,u,↓reduceIte]
    have := pure_rate (k+l) (by omega)
    omega
  simp only [mixer,excess,h,u,↓reduceIte]

end Ternary.QuinceInclude
