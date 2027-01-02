import Ternary.QuinceMissingProduct

/-! Exchanging singleton and pair matches. -/
namespace Ternary.QuinceCopies
open Cycle Lift
set_option maxHeartbeats 24300000
set_option maxRecDepth 24306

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
theorem side (v : Fin 3) (s : Side) (k l : Nat) :
    copies v s*feed l k=feed (skips v s+l) (pinned v s+k) := by
  cases s with
  | one a | omitOne a =>
    by_cases z : a=v
    · subst a
      simp [feed,copies,pinned,skips,Nat.pow_add] <;> split <;> simp
    simp [feed,copies,pinned,skips,z]

end Ternary.QuinceCopies
