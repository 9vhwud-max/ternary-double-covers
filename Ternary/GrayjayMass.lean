import Ternary.BeachjayBound

/-! A component balance equation rules out isolated rows and columns. -/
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

def point (a b : Hue) : Int := if b=a then 1 else 0

theorem read (x : Hue) (p : Hue → Int) :
    total (fun u => p u*point u x)=p x := by
  rcases letters x with rfl|rfl|rfl <;> simp [total,point]

theorem column (x : Hue) (p : Hue → Int) :
    total (fun u => p u*point x u)=p x := by
  rcases letters x with rfl|rfl|rfl <;> simp [total,point]

def Fair (E : Hue → Hue → Prop) (p q : Hue → Int) :=
  ∀ A B : Hue → Int, (∀ u v, ¬E u v → A u=B v) →
    total (fun u => p u*A u)=total (fun v => q v*B v)

theorem near_row {E : Hue → Hue → Prop} {p q : Hue → Int}
    (h : Fair E p q) (a : Hue) (m : p a≠0) : ∃ b, Connected E a b := by
  apply Classical.byContradiction
  intro n
  have t : ∀ u v, ¬E u v → point a u=(0:Int) := by
    intro u v e
    have z : u≠a := by
      intro w
      subst u
      exact n ⟨v,fun _ _ c => c _ _ e⟩
    simp [point,z]
  have x := h (point a) (fun _ => 0) t
  rw [column] at x
  simp [total] at x
  exact m x

theorem near_col {E : Hue → Hue → Prop} {p q : Hue → Int}
    (h : Fair E p q) (b : Hue) (m : q b≠0) : ∃ a, Connected E a b := by
  apply Classical.byContradiction
  intro n
  have t : ∀ u v, ¬E u v → (0:Int)=point b v := by
    intro u v e
    have z : v≠b := by
      intro w
      subst v
      exact n ⟨u,fun _ _ c => c _ _ e⟩
    simp [point,z]
  have x := h (fun _ => 0) (point b) t
  rw [column] at x
  simp [total] at x
  exact m x.symm

end Ternary.Grayjay
