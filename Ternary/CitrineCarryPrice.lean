import Ternary.CitrineCarryScale

/-! Charging the gate to the current branching gain. -/
namespace Ternary.CitrineCarry
open Cycle Lift
set_option maxHeartbeats 12710000
set_option maxRecDepth 12716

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
theorem cost (p : h≤2^s) : (h+1)*(h+1+1)+1≤cap s := by
  have e := edge p
  rw [cap,Nat.pow_add]
  refine Nat.le_trans (show (h+1)*(h+1+1)+1≤(h+1+1)*(h+1+1) from ?_) ?_
  · rw [Nat.add_mul (h+1) 1,Nat.one_mul]
    omega
  exact Nat.mul_le_mul (by omega) (by omega)

theorem axes (p : h≤2^s) (v : scale s*h≤H+scale s) :
    (3*(h+1+1))^(h+1)≤2^H*cap s := by
  apply Nat.le_trans (Nat.pow_le_pow_left (edge p) (h+1))
  rw [←Nat.pow_mul,cap,←Nat.pow_add,Nat.mul_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Ternary.CitrineCarry
