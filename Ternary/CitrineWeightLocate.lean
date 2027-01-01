import Ternary.CitrineLiftAdvance

/-! Interpolation across all dimensions below a cap. -/
namespace Ternary.CitrineWeight
open Cycle Lift
set_option maxHeartbeats 12760000
set_option maxRecDepth 12766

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
open CitrineLift (capital)
theorem restrictPower (p : 0<C) (v : C*2^h≤n) (u : n≤2^H) : h≤H := by
  apply Nat.le_of_not_gt
  intro e
  have a := Nat.pow_le_pow_right (by decide : 0<2) (show H+1≤h from e)
  have b := CitrineMixed.big (2^h) p
  have c := Nat.two_pow_pos H
  rw [Nat.pow_succ] at a
  rw [Nat.mul_comm] at b
  omega

theorem select (a : Reach H J) (p : 0<J) (v : n≤2^H) :
    ∃ h, Target (2^h) n ∧ n≤2*capital J*2^h := by
  have j := CitrineLift.positive p
  rcases ReefMatrix.locate j (by decide : 2≤2) n with u|⟨h,l,r⟩
  · exact ⟨0,ReefNotice.first n,by rw [Nat.pow_zero,Nat.mul_one]; omega⟩
  have t := restrictPower j l v
  refine ⟨h,CitrineLift.reach a p t n l,?_⟩
  apply Nat.le_trans (Nat.le_of_lt r)
  rw [Nat.pow_succ]
  exact Nat.le_of_eq (by ac_rfl)

end Ternary.CitrineWeight
