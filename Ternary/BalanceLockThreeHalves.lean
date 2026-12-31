import Ternary.BalanceShapeStrict

/-! The sharp balanced six-slot bound on tables and actual covers. -/
namespace Ternary.BalanceLock
open Cycle Lift
set_option maxHeartbeats 8120000
set_option maxRecDepth 8126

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
theorem sharp {W : Atlas d} {g : Tables d} (c : Exact W g) (h : Balanced W) :
    3*2^d≤2*bill g := by
  rcases TagAngle.alternative c h with t | ⟨i,j,u,v,k,_,n,p⟩
  · exact TagJoint.linear_bound c h t
  exact BalanceStep.balanced_jump c h (BalanceShape.strict c p n)

theorem boxes {W : Atlas d} {L : List (Box d)} (c : Double L) (h : Balanced W)
    (b : Bronzejay.Uses L W) : 3*2^d≤2*L.length := by
  obtain ⟨g,e,t⟩ := TagBlock.build L _ b
  have p : Exact W g := fun x => (t x).trans (c _)
  rw [←e]
  exact sharp p h

end Ternary.BalanceLock
