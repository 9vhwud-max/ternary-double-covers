import Ternary.AsphodelLoseInteger

/-! The two base thresholds. -/
namespace Ternary.AsphodelLose
open Cycle Lift
set_option maxHeartbeats 15960000
set_option maxRecDepth 15966

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelLow AsphodelFans AsphodelShelf
variable {d t M H r R q s U Y : Nat} {L : List (Box d)}
open AsphodelLimit
theorem levels (g : Room d t M H) :
    (t^3≤d^2*raise (t^3) (d^2) ∧ d^2*raise (t^3) (d^2)≤2*t^3) ∧
    (t^2≤d*raise (t^2) d ∧ d*raise (t^2) d≤2*t^2) :=
  ⟨bracket _ _ (Nat.pow_pos (dim g)) (enough g),bracket _ _ (dim g) (enough_two g)⟩

end Ternary.AsphodelLose
