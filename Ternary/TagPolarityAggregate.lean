import Ternary.TagPolarityFloor

/-! A floor at each slot and a local bill add in the mirror estimate. -/
namespace Ternary.TagPolarity
open Cycle Lift
set_option maxHeartbeats 7940000
set_option maxRecDepth 7946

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
open TagBlock (Link)
open TagExterior (Square value plane)
open TagGap (DoubleCell)
open TagSymmetry (opposite paired Solo Exclusive)
open TagRelation (Moves Shape)
open TagChoice (third read3 signs determined)
open TagRank (Locked)
open TagHeavy (active_point four_plus extra)
open TagMap (Triple)
open Sandjay (along)
open TagInduction (cube scale floor_one base weight cube_pay square_pay)
open TagCritical (Apart move2)
open TagFamily (Pinned)
open TagFormula (costs)
open Fernjay (erase mirror)
theorem collect (W : Atlas d) (g : Tables d) (e : Colors d)
    (q : ∀ s, Flat (special e (W s)) (g s)) (r : Six → Nat)
    (b : ∀ s x, r s≤g s x) (k : Nat)
    (p : ∀ y, k≤sum6 (fun s => g s (observe (W s) y))) :
    (k+sum6 r)*2^d≤2*bill g := by
  let f : Tables d := fun s x => g s (observe (W s) (sample e x))
  have y := weight (fun x => sum6 (fun s => f s x)) k (fun _ => p _)
  rw [area6] at y
  have m : bill f+sum6 (fun s => 2^d*r s)≤2*bill g := by
    unfold bill
    rw [←sum_add,←sum_mul]
    apply sum_le
    intro s
    rw [Nat.mul_comm (2^d)]
    exact budget _ _ _ (q s) _ (b s)
  rw [sum_mul,Nat.mul_comm (2^d)] at m
  rw [Nat.add_mul]
  exact Nat.le_trans (Nat.add_le_add_right y _) m

end Ternary.TagPolarity
