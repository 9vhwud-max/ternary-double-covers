import Ternary.BalanceStepQuarters

/-! A strict improvement over five quarters reaches three halves. -/
namespace Ternary.BalanceStep
open Cycle Lift
set_option maxHeartbeats 8080000
set_option maxRecDepth 8086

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
theorem jump {f : Bits d → Nat} (h : Quad f) (n : 5*2^d<4*area f) :
    3*2^d≤2*area f := by
  obtain ⟨k,e⟩ := quarters h
  have m : 6≤k := by
    apply Nat.le_of_not_lt
    intro z
    have q := Nat.mul_le_mul_left (2^d) (show k≤5 by omega)
    omega
  have t := Nat.mul_le_mul_left (2^d) m
  omega

theorem balanced_jump {W : Atlas d} {g : Tables d} (c : Exact W g) (h : Balanced W)
    (n : 5*2^d<4*bill g) : 3*2^d≤2*bill g := by
  rw [←TagMass.mass] at n ⊢
  exact jump (TagAngle.quadratic c h) n

end Ternary.BalanceStep
