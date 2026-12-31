import Ternary.GulljayObstruction

/-! One letter of weight two certifies a common selected class. -/
namespace Ternary.Cinderjay
open Cycle Lift
set_option maxHeartbeats 7380000
set_option maxRecDepth 7386

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total Flag Chart)
open Waterjay (coord)
open Emberjay Treejay
open Nightsun (Family Marked tails forget Under)
variable {d k : Nat}
open Firejay
open Dawnjay
open Woodjay
open Inkbird (Square Margins)
open Pinejay (Connected Compatible)
open Amberjay (mark)
open Stonjay (projection)
open Grayjay (point Fair)
open Rockjay (Flows)
open Copperjay
open Rainjay (alt)

/-- Double the weight of the selected letter. -/
def heavy (a : Hue) : Bias where
  w := fun x => if x=a then 2 else 1
  M := 4
  pivot := a
  sum := by revert a; decide
  pos := by revert a; decide
  cap := by revert a; decide
  tied := by revert a; decide

def flip (a x : Hue) : Int := if x=a then -2 else 1

theorem centered (a : Hue) : total (flip a)=0 := by revert a; decide

theorem price (a x : Hue) :
    tilt (heavy a) x=if x=a then (2:Int) else 1 := by revert a x; decide

def Together (E : Hue → Hue → Prop) (a b : Hue) :=
  ∀ u v, E u v → (u=a ↔ v=b)

theorem locked {E : Hue → Hue → Prop} {a b : Hue} (t : Together E a b) :
    BalancedPair (heavy a) (heavy b) E := by
  apply Gulljay.necessary (Q:=fun u v => flip a u*flip b v)
  · constructor
    · intro u
      have p := centered b
      simp only [total] at p ⊢
      grind
    intro v
    have p := centered a
    simp only [total] at p ⊢
    grind
  intro x y h
  rw [price,price]
  by_cases m : x=a
  · have j := (t x y h).mp m
    simp [flip,m,j]
  have j : y≠b := fun q => m ((t x y h).mpr q)
  simp [flip,m,j]

end Ternary.Cinderjay
