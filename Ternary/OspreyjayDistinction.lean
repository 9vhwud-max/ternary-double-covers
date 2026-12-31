import Ternary.OspreyjayJoint

/-! An obstruction to the single-cell path test that still admits balanced weights. -/
namespace Ternary.Ospreyjay
open Cycle Lift
set_option maxHeartbeats 7390000
set_option maxRecDepth 7396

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
open Cinderjay

/-- The tag alphabet containing all binary words and one constant third word. -/
def profile (a b : Hue) := (a=2 ↔ b=2)

theorem switch {a b : Hue} (c : Pinejay.Connected profile a b) :
    decide (a=2)≠decide (b=2) := by
  have z := c (fun u => decide (u=2)) (fun v => !decide (v=2)) (by
    intro u v n
    by_cases p : u=2 <;> by_cases q : v=2 <;> simp_all [profile])
  intro t
  rw [t] at z
  cases p : decide (b=2) <;> simp [p] at z

theorem no_route (a b c : Hue) :
    ¬(Pinejay.Connected profile a b ∧ Pinejay.Connected profile a c ∧
       Pinejay.Connected profile b c) := by
  rintro ⟨h,k,s⟩
  have p := switch h
  have q := switch k
  have v := switch s
  cases x : decide (a=2) <;> cases y : decide (b=2) <;> cases z : decide (c=2) <;>
    simp [x,y,z] at p q v

theorem still_balanced : BalancedPair (heavy 2) (heavy 2) profile :=
  locked fun _ _ h => h

end Ternary.Ospreyjay
