import Ternary.BalanceShapeEquality

/-! One common disagreement point excludes five quarters. -/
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
theorem strict {W : Atlas d} {g : Tables d} {i j : Fin d} {u v : Six} {k : Int}
    (c : Exact W g) (p : Pattern g i j u v k) (n : k≠0) : 5*2^d<4*bill g := by
  apply Nat.lt_of_not_le
  intro h
  have r := equal_squares p n h
  obtain ⟨x,e⟩ := TagSplit.avoid (W u) (W v)
  let y : Bits d := fun _ => false
  have eu : observe (W u) x=y := by funext l; simp [observe,(e l).1,y]
  have ev : observe (W v) x=y := by funext l; simp [observe,(e l).2,y]
  have m : (fun s => square (g s) i j (observe (W s) x))=
      (fun s => square (g s) i j y) := by
    funext s
    by_cases a : s=u
    · rw [a,eu]
    by_cases b : s=v
    · rw [b,ev]
    have z (t : Bits d) : square (g s) i j t=1 :=
      BalanceEven.tight p.ne (BalanceEven.prices p n t) (Nat.le_of_eq (r t)) s a b
    rw [z,z]
  have l := BalanceCube.six c i j x
  rw [m,r] at l
  omega

end Ternary.BalanceShape
