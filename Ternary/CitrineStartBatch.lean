import Ternary.CitrineReadInterval

/-! Repeating a scale by a fixed number of layers. -/
namespace Ternary.CitrineStart
open Cycle Lift
set_option maxHeartbeats 12730000
set_option maxRecDepth 12736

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
theorem block (b : Reach H (factor s^n)) (p : h≤2^s) (v : scale s*h≤H+scale s)
    (j : Nat) : Reach (H+j*h) (factor s^(n+j)) := by
  induction j with
  | zero => simpa only [Nat.zero_mul,Nat.add_zero] using b
  | succ j ih =>
    rw [Nat.succ_mul j h,←Nat.add_assoc,←Nat.add_assoc n j 1,Nat.pow_succ,Nat.mul_comm _ (factor s)]
    exact CitrineRead.extend ih p (by omega)

def roof (s i : Nat) := scale s*(2^i-1)

theorem payment (s i : Nat) : scale s*2^i=roof s i+scale s := by
  unfold roof
  rw [←Nat.mul_succ]
  exact congrArg (scale s * ·) (Nat.sub_add_cancel (Nat.two_pow_pos i)).symm

end Ternary.CitrineStart
