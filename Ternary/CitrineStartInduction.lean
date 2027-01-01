import Ternary.CitrineStartBatch

/-! A dyadic schedule with increasing arities. -/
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
theorem increase (s i : Nat) : roof s (i+1)=roof s i+scale s*2^i := by
  have v := Nat.two_pow_pos i
  rw [roof,roof,Nat.pow_succ,←Nat.mul_add]
  exact congrArg (scale s * ·) (show 2^i*2-1=2^i-1+2^i by omega)

theorem stages (s i : Nat) (p : i≤s+1) :
    Reach (roof s i) (factor s^(scale s*i)) := by
  induction i with
  | zero =>
    simp only [roof,Nat.pow_zero,Nat.sub_self,Nat.mul_zero]
    intro t h
    rw [Nat.eq_zero_of_le_zero h,Nat.pow_zero]
    exact CitrineBranch.one
  | succ i ih =>
    rw [increase,Nat.mul_succ (scale s) i]
    exact block (ih (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.le_of_eq (payment s i)) (scale s)

end Ternary.CitrineStart
