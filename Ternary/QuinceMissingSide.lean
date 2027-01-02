import Ternary.QuinceWeightSize

/-! The low multiplier detects a matched singleton. -/
namespace Ternary.QuinceMissing
open Cycle Lift
set_option maxHeartbeats 24290000
set_option maxRecDepth 24296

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
def feed (k l : Nat) := if k=0 then 2^l else 0

theorem side (v : Fin 3) (s : Side) (k l : Nat) :
    ways v s*feed k l=feed (pinned v s+k) (skips v s+l) := by
  cases s with
  | one a | omitOne a =>
    by_cases z : a=v
    · subst a
      simp [feed,ways,pinned,skips,Nat.pow_add] <;> split <;> simp
    simp [feed,ways,pinned,skips,z,Ne.symm z]

end Ternary.QuinceMissing
