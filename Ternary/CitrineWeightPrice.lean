import Ternary.CitrineWeightLocate

/-! A nearly inverse relative excess estimate. -/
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
theorem multiply (u : n≤2*capital J*2^h) (v : 2^h*e≤4*U) :
    n*e≤8*capital J*U := by
  calc
    _ ≤ 2*capital J*2^h*e := Nat.mul_le_mul_right e u
    _ = 2*capital J*(2^h*e) := Nat.mul_assoc _ _ _
    _ ≤ 2*capital J*(4*U) := Nat.mul_le_mul_left _ v
    _ = 8*capital J*U := by rw [show 8=2*4 by decide]; ac_rfl

theorem price (a : Reach H J) (p : 0<J) (v : n≤2^H) :
    ∃ e, Realized n (2^n+e) ∧ n*e≤8*capital J*2^n := by
  obtain ⟨h,⟨e,r,g⟩,u⟩ := select a p v
  exact ⟨e,r,multiply u g⟩

end Ternary.CitrineWeight
