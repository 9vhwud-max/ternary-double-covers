import Ternary.BalanceCubeSquare

/-! Local physical squares need at least six occurrences. -/
namespace Ternary.BalanceCube
open Cycle Lift
set_option maxHeartbeats 8090000
set_option maxRecDepth 8096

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
theorem six {W : Atlas d} {g : Tables d} (c : Exact W g)
    (i j : Fin d) (x : Colors d) :
    6≤sum6 (fun s => square (g s) i j (observe (W s) x)) := by
  let V : Atlas 2 := fun s => pairWord i j (W s)
  let t : Tables 2 := fun s y => g s (fill2 i j (observe (W s) x) y)
  have e : Exact V t := by
    intro y
    simp only [V,t,read]
    exact c _
  obtain ⟨L,b,q⟩ := TagCounting.realize _ _ e
  have h := Chart.cert2.sound b
  rw [q] at h
  simpa only [bill,t,price] using h

theorem mass (g : Tables d) (i j : Fin d) :
    area (fun y => sum6 (fun s => square (g s) i j y))=4*bill g := by
  rw [area6 (fun s => square (g s) i j)]
  simp only [bill,square,Sandjay.axis,sum_mul]
  omega

end Ternary.BalanceCube
