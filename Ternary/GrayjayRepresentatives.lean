import Ternary.GrayjayMass

/-! Coordinated choices of row and column anchors in each component. -/
namespace Ternary.Grayjay
open Cycle Lift
set_option maxHeartbeats 7340000
set_option maxRecDepth 7346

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

/-- Row representatives are chosen extensionally from their reachable columns. -/
theorem reps {E : Hue → Hue → Prop} {p q : Hue → Int}
    (h : Fair E p q) (p0 : ∀ a, p a≠0) (q0 : ∀ b, q b≠0) :
    ∃ X Y : Hue → Hue, (∀ v, Connected E (X v) v) ∧
      (∀ u, Connected E u (Y u)) ∧ (∀ u v, ¬E u v → Y u=Y (X v)) := by
  let X := fun v => Classical.choose (near_col h v (q0 v))
  let Y := fun u => Classical.choose (near_row h u (p0 u))
  have a (v : Hue) : Connected E (X v) v := Classical.choose_spec (near_col h v (q0 v))
  have b (u : Hue) : Connected E u (Y u) := Classical.choose_spec (near_row h u (p0 u))
  refine ⟨X,Y,a,b,?_⟩
  intro u v t
  have z (A B : Hue → Bool) (m : Compatible E A B) : A u=A (X v) :=
    (m u v t).trans (a v A B m).symm
  have r : Connected E u=Connected E (X v) := by
    funext l
    apply propext
    exact ⟨fun i A B m => (z A B m).symm.trans (i A B m),
      fun i A B m => (z A B m).trans (i A B m)⟩
  have e {f g : Hue → Prop} (s : f=g) (i : ∃ j, f j) (k : ∃ j, g j) :
      Classical.choose i=Classical.choose k := by
    subst g
    rfl
  exact e r (near_row h u (p0 u)) (near_row h (X v) (p0 _))

end Ternary.Grayjay
