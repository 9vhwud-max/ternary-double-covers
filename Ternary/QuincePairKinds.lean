import Ternary.QuincePairGross

/-! Pure powers and mixed masks. -/
namespace Ternary.QuincePair
open Cycle Lift
set_option maxHeartbeats 24310000
set_option maxRecDepth 24316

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
theorem kinds (k l : Nat) :
    gross k l=if k+l=0 then 2 else if k*l=0 then 2^(k+l) else 0 := by
  by_cases a : k=0 <;> by_cases b : l=0 <;> simp [gross,feed,a,b,Nat.mul_eq_zero]

end Ternary.QuincePair
