import Ternary.BalanceEvenEquality

/-! A tight bill forces the same square sum on every Boolean input. -/
namespace Ternary.BalanceShape
open Cycle Lift
set_option maxHeartbeats 8110000
set_option maxRecDepth 8116

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open TagMass (total)
open TagJoint (flip)
open TagAngle (Quad Linear)
open TagObstruction (Pattern)
open Bronzejay (Balanced)
open BalanceCore (part spanCost same_sum smaller)
open Sandjay (along)
open BalanceCube (square)
theorem constant (f : Bits d → Nat) (k : Nat) (l : ∀ y, k≤f y)
    (u : area f≤k*2^d) : ∀ y, f y=k := by
  let q := fun y => f y-k
  have e : f=fun y => k+q y := by
    funext y
    exact (Nat.add_sub_of_le (l y)).symm
  have b := congrArg (area (n:=d)) e
  rw [Marshjay.add,Marshjay.const,Nat.mul_comm (2^d)] at b
  intro y
  have v := Juniperjay.at_point q y
  have w := l y
  change f y-k≤area q at v
  omega

theorem equal_squares {g : Tables d} {i j : Fin d} {u v : Six} {k : Int}
    (p : Pattern g i j u v k) (n : k≠0) (h : 4*bill g≤5*2^d) :
    ∀ y, sum6 (fun s => square (g s) i j y)=5 := by
  apply constant
  · exact fun y => BalanceEven.five p.ne (BalanceEven.prices p n y)
  rwa [BalanceCube.mass]

end Ternary.BalanceShape
