import Ternary.BalanceCoreFace

/-! Subtracting opposite sums eliminates the varying first differences. -/
namespace Ternary.BalanceCore
open Cycle Lift
set_option maxHeartbeats 8070000
set_option maxRecDepth 8076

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
def spanCost (f : Bits d → Nat) (x : Bits d) := f x+f (flip x)

theorem changed (x : Bits d) (i : Fin d) (a : Bool) :
    flip (put x i a)=put (flip x) i (!a) := by
  rw [TagJoint.flip,Fernjay.shifted,Bool.true_xor]
  rfl

theorem same_sum {f : Bits (d+1) → Nat} (p : Quad f) (x y : Bits d) :
    spanCost (part f true) x+spanCost (part f false) y=
    spanCost (part f false) x+spanCost (part f true) y := by
  let F := fun z => (spanCost (part f true) z : Int)-spanCost (part f false) z
  have q : F x=F y := by
    apply everywhere F _ x y
    intro i z a b
    have e := parallel p i z (flip z)
    unfold slope at e
    cases a <;> cases b <;> simp only [F,spanCost,changed,Bool.not_true,Bool.not_false] <;> omega
  unfold F at q
  omega

end Ternary.BalanceCore
