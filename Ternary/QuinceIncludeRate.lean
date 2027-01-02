import Ternary.QuincePairKinds

/-! A price for a nonempty pure mask. -/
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
def rate (t : Nat) := 2^(t-1)-1

theorem pure_rate (q : Nat) (h : 0<q) : 2^q=2+2*rate q := by
  cases q with
  | zero => omega
  | succ q =>
    have a := Nat.two_pow_pos q
    simp only [rate,Nat.add_sub_cancel,Nat.pow_succ]
    omega

end Ternary.QuinceInclude
