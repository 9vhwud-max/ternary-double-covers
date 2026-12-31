import Ternary.GrayjayRepresentatives

/-! Unit integer transfers along missing-cell paths and their mixtures. -/
namespace Ternary.Rockjay
open Cycle Lift
set_option maxHeartbeats 7350000
set_option maxRecDepth 7356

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

def Route (E : Hue → Hue → Prop) (a b : Hue) (Q : Square) :=
  (∀ x y, E x y → Q x y=0) ∧
  (∀ x, total (Q x)=point a x) ∧ (∀ y, total (fun x => Q x y)=point b y)

theorem path {E : Hue → Hue → Prop} {a b : Hue} (t : Connected E a b) :
    ∃ Q, Route E a b Q := by
  obtain ⟨Q,m,f⟩ := Pinejay.route t
  refine ⟨fun x y => mark a b x y-Q x y,fun x y r => by simp only [f x y r,Int.sub_self],?_,?_⟩
  · intro x
    have c := m.1 x
    have v : total (mark a b x)=point a x := by
      rcases letters b with rfl|rfl|rfl <;> by_cases p : x=a <;> simp [point,Amberjay.mark,p,total]
    simp only [total] at v c ⊢
    omega
  intro y
  have c := m.2 y
  have v : total (fun x => mark a b x y)=point b y := by
    rcases letters a with rfl|rfl|rfl <;> by_cases p : y=b <;> simp [point,Amberjay.mark,p,total]
  simp only [total] at c v ⊢
  omega

def mix (p : Hue → Int) (W : Hue → Square) : Square :=
  fun x y => total fun u => p u*W u x y

theorem rows (p : Hue → Int) (W : Hue → Square) (x : Hue) :
    total (mix p W x)=total (fun u => p u*total (W u x)) := by
  simp only [mix,total]
  grind

theorem cols (p : Hue → Int) (W : Hue → Square) (y : Hue) :
    total (fun x => mix p W x y)=total (fun u => p u*total (fun x => W u x y)) := by
  simp only [mix,total]
  grind

end Ternary.Rockjay
