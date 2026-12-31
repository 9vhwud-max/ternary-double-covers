import Ternary.BalanceEvenFive

/-! Equality prices each of the four single slots at one. -/
namespace Ternary.BalanceEven
open Cycle Lift
set_option maxHeartbeats 8100000
set_option maxRecDepth 8106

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
theorem tight {f : Six → Nat} {u v : Six} (r : u≠v) (p : Floors f u v)
    (z : sum6 f≤5) (s : Six) (a : s≠u) (b : s≠v) : f s=1 := by
  let g := fun t => if t=s then f t-1 else f t
  have m := p.2 s a b
  have q : f=fun t => g t+(if t=s then 1 else 0) := by
    funext t
    by_cases e : t=s
    · subst t;simp [g];omega
    simp [g,e]
  have e := congrArg sum6 q
  rw [sum_add,one6] at e
  by_cases n : f s=1
  · exact n
  have h : Floors g u v := by
    constructor
    · simpa [g,Ne.symm a,Ne.symm b] using p.1
    intro t k l
    by_cases w : t=s
    · subst t
      simp [g]
      omega
    simpa [g,w] using p.2 t k l
  have w := five r h
  omega

end Ternary.BalanceEven
