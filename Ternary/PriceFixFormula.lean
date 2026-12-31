import Ternary.PriceFixPartition

/-! An affine aggregate in an exact system satisfies the endpoint identity. -/
namespace Ternary.PriceFix
open Cycle Lift
set_option maxHeartbeats 8560000
set_option maxRecDepth 8566

open Rustywing (Hue)
open Marshjay
open Larkjay
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Fernjay (Flat slope bend erase mirror)
open Bronzejay (Six Atlas Twice)
open TagProjection
open TagMass (total)
open TagAngle (Linear)
open BalanceCost (upper)
variable {d : Nat}
theorem formula {W : Atlas d} {g : Tables d} (h : Exact W g) (m : Linear (total g)) :
    2*total g (fun _ => false)+total g (fun _ => true)=6 := by
  have r := congrArg (PriceGrid.world (n:=d)) (funext (triple _ m))
  simp only [part,PriceGrid.add,PriceGrid.balanced_sum h,PriceGrid.const] at r
  apply Nat.eq_of_mul_eq_mul_left (show 0<3^d by exact Nat.pow_pos (by decide))
  rw [Nat.mul_add,Nat.mul_left_comm]
  omega

end Ternary.PriceFix
