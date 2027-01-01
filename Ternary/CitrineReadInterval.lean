import Ternary.CitrineReadAdmissible

/-! Reaching the entire intervening interval of gains. -/
namespace Ternary.CitrineRead
open Cycle Lift
set_option maxHeartbeats 12720000
set_option maxRecDepth 12726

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
def Reach (H J : Nat) := ∀ t : Nat, t≤H → Supply (2^t) J

theorem extend (b : Reach H J) (p : h≤2^s) (v : scale s*h≤H+scale s) :
    Reach (H+h) (factor s*J) := by
  intro t u
  by_cases c : t≤H
  · exact moreRoom (b t c) (by
      rw [Nat.mul_comm]
      exact CitrineMixed.big J (CitrineCarry.positive s).2)
  have w : t-H≤h := by omega
  have m := step (b H (Nat.le_refl _)) (Nat.le_trans w p)
    (Nat.le_trans (Nat.mul_le_mul_left (scale s) w) v)
  rw [Nat.add_sub_of_le (Nat.le_of_lt (Nat.lt_of_not_ge c))] at m
  exact m

end Ternary.CitrineRead
