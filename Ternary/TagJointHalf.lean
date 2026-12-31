import Ternary.TagJointTags

/-! A linear table has half-integral normalized cost. -/
namespace Ternary.TagJoint
open Cycle Lift
set_option maxHeartbeats 8060000
set_option maxRecDepth 8066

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
open TagExterior (value plane)
open Bronzejay (Balanced Twice pair_only)
open Clayjay (Thin Avoid Block)
open Limetail (Match banned distinct)
open TagPairs (occ)
open TagAssign (piece inj)
open TagMass (total)
open TagFlat (Synchronized)
open TagObstruction (Pattern)
open TagAngle (Quad Linear)
open TagCounting (emit)
def flip (x : Bits d) := shift (fun _ => true) x

theorem linear_bill (f : Bits d → Nat) (p : Linear f) :
    2*area f=2^d*(f (fun _ => false)+f (fun _ => true)) := by
  let E : Bits d := fun _ => true
  have h : Flat E f := fun i j n _ _ => p i j n
  have r (x : Bits d) : Fernjay.erase E x=(fun _ => false) := by
    funext i; simp [E,Fernjay.erase]
  have y : shift E (fun _ => false)=fun _ => true := by funext i; rfl
  have q := congrArg (area (n:=d)) (funext (Fernjay.mirror E f h))
  simp only [r,y] at q
  rw [Marshjay.add,translate,Marshjay.const] at q
  omega

theorem linear_bound {W : Atlas d} {g : Tables d}
    (c : Exact W g) (h : Balanced W) (z : Linear (total g)) :
    3*2^d≤2*bill g := by
  have q := linear_bill _ z
  rw [TagMass.mass] at q
  have a := strict c h
  generalize total g (fun _ => false)+total g (fun _ => true)=k at q
  by_cases u : k≤2
  · have m := Nat.mul_le_mul_left (2^d) u
    omega
  rw [q,Nat.mul_comm 3]
  exact Nat.mul_le_mul_left _ (by omega)

end Ternary.TagJoint
