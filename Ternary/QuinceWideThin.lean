import Ternary.QuinceBalanceIdentity

/-! Which masks pay no premium. -/
namespace Ternary.QuinceWide
open Cycle Lift
set_option maxHeartbeats 24350000
set_option maxRecDepth 24356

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
theorem thin {k l : Nat} (v : k+l≤1) : excess k l=0 ∧ mixer k l=0 := by
  have z : k*l=0 := by
    rw [Nat.mul_eq_zero]
    omega
  simp [excess,mixer,rate,z,show k+l-1=0 by omega]

end Ternary.QuinceWide
