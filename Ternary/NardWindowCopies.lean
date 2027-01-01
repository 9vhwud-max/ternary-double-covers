import Ternary.NardWindowExtend

/-! Reusing the same scale a fixed number of times. -/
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
theorem block (b : Reach H J) (p : h≤2^s) (v : 5*h≤H+5) (j : Nat) :
    Reach (H+j*h) (factor s^j*J) := by
  induction j with
  | zero => simpa only [Nat.zero_mul,Nat.add_zero,Nat.pow_zero,Nat.one_mul] using b
  | succ j ih =>
    rw [Nat.succ_mul j h,←Nat.add_assoc,Nat.pow_succ,Nat.mul_comm _ (factor s),
      Nat.mul_assoc]
    exact extend ih p (by omega)

end Ternary.NardWindow
