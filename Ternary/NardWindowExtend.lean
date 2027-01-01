import Ternary.NardFlagStep

/-! All intermediate heights may use the last admissible gate. -/
namespace Ternary.NardWindow
open Cycle Lift
set_option maxHeartbeats 13670000
set_option maxRecDepth 13676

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
open CitrineRead (Reach)
open CitrineLift (capital)
open NardSaved (span)
open NardCache (width)
open NardSteps (cap factor)
theorem extend (b : Reach H J) (p : h≤2^s) (v : 5*h≤H+5) :
    Reach (H+h) (factor s*J) := by
  intro t u
  by_cases c : t≤H
  · exact moreRoom (b t c) (by
      rw [Nat.mul_comm]
      exact CitrineMixed.big J (NardSteps.positive s).2)
  have w : t-H≤h := by omega
  have m := NardFlag.step (b H (Nat.le_refl _)) (Nat.le_trans w p)
    (Nat.le_trans (Nat.mul_le_mul_left 5 w) v)
  rw [Nat.add_sub_of_le (Nat.le_of_lt (Nat.lt_of_not_ge c))] at m
  exact m

end Ternary.NardWindow
