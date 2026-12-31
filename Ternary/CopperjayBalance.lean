import Ternary.RockjayFlow

/-! Construct the weighted reflection matrix from the balanced component constraint. -/
namespace Ternary.Copperjay
open Cycle Lift
set_option maxHeartbeats 7360000
set_option maxRecDepth 7366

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

def rowMass (p q : Bias) (u : Hue) : Int := tilt p u*(q.M : Int)

def BalancedPair (p q : Bias) (E : Hue → Hue → Prop) :=
  Fair E (rowMass p q) (rowMass q p)

theorem nonzero (p q : Bias) (a : Hue) : rowMass p q a≠0 := by
  have m : 0<q.M := (Beachjay.menu q).pos
  have h : 0<p.w a*q.M := Nat.mul_pos (p.pos a) m
  rw [rowMass,tilt,←Int.natCast_mul]
  omega

theorem build {p q : Bias} {E : Hue → Hue → Prop} (h : BalancedPair p q E) :
    ∃ Q : Square, Margins Q ∧ ∀ x y, E x y → Q x y=tilt p x*tilt q y := by
  obtain ⟨W,z,u,v⟩ := Rockjay.send h (nonzero p q) (nonzero q p)
  refine ⟨fun x y => tilt p x*tilt q y-W x y,⟨?_,?_⟩,?_⟩
  · intro x
    have y := u x
    have w := tilt_mass q
    simp only [total,rowMass] at y w ⊢
    grind
  · intro y
    have x := v y
    have w := tilt_mass p
    simp only [total,rowMass] at x w ⊢
    grind
  intro a b t
  simp only [z a b t,Int.sub_zero]

end Ternary.Copperjay
