import Ternary.CitrineLiftCapital

/-! Raising the target by spending physical dimensions. -/
namespace Ternary.CitrineLift
open Cycle Lift
set_option maxHeartbeats 12750000
set_option maxRecDepth 12756

open ForkBoard (Floor tensor)
open ForkSeat (Seat)
open GrovePath (Entry Sound Move)
open GroveStage (Short Aligned)
open GroveBulk (Portal)
open BraidLine (attach)
open BraidSites (Small combine)
open BraidPly (Family more expand)
open BraidDeep (Meter goes Rise Sync)
open BraidPlan (Via)
open BraidSupply (connect)
open MyrrhBloom (Gate)
variable {k F G A B m n i j t d a b u v w g : Nat} {X Y : Family}
variable {S : Meter X} {T : Meter Y} {x y z : X.board.Key}
variable {d' a' b' : Nat} {l l' r r' : Y.board.Key}
open CitrineRange (Limit Rule Read limit stationary changes)
open ReefPair (Coloring)
open BraidKeys (Mean)
open ReefNumber (Yield)
variable {J H L M R D N h s : Nat}
open CitrineBranch (Supply moreRoom)
open CitrineCarry (scale cap factor)
open CitrineRead (Reach)
open CitrineStart (roof stages)
open ReefNotice (Target)
variable {e U C : Nat}
open CitrineFull (cost)
theorem advance (p : 0<J) (b : d≤2^(h+1)*J)
    (u : Yield (2^(h+1)) (J*J) d) (s : capital J*2^(h+1)≤n)
    (ih : ∀ m, capital J*2^h≤m → Target (2^h) m) :
    Target (2^(h+1)) n := by
  have w := bill b
  rw [Nat.pow_succ,←Nat.mul_assoc] at s
  have a := ReefNotice.improve (A:=2) (h:=h) u (Nat.mul_pos p p)
    (ih (n-4*2*(J*J)*d) (by omega))
  rw [Nat.sub_add_cancel (show 4*2*(J*J)*d≤n by omega)] at a
  exact a

theorem reach (a : Reach H J) (p : 0<J) (t : h≤H) :
    ∀ n, capital J*2^h≤n → Target (2^h) n := by
  induction h with
  | zero => exact fun n _ => ReefNotice.first n
  | succ h ih =>
    intro n s
    obtain ⟨d,b,u⟩ := CitrineBranch.yieldAt (a _ t) (Nat.two_pow_pos _)
    exact advance p b u s (ih (by omega))

end Ternary.CitrineLift
