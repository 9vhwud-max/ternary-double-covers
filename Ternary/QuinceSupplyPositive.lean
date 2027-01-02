import Ternary.QuinceSlackDemand

/-! There is a strictly positive reserve. -/
namespace Ternary.QuinceSupply
open Cycle Lift
set_option maxHeartbeats 24370000
set_option maxRecDepth 24376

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
theorem positive (h : Double L) (e : Colors d) : 0<half L e := by
  have t := PulsatillaScore.uniform h e
  rw [(identity h e).1] at t
  have p := Nat.two_pow_pos d
  by_cases g : half L e=0
  · simp [g] at t; omega
  omega

end Ternary.QuinceSupply
