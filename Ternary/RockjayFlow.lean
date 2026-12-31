import Ternary.RockjayPaths

/-! An integral matrix supported on the missing cells with prescribed margins. -/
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

def Flows (E : Hue → Hue → Prop) (p q : Hue → Int) (W : Square) :=
  (∀ x y, E x y → W x y=0) ∧
  (∀ x, total (W x)=p x) ∧ (∀ y, total (fun x => W x y)=q y)

theorem split3 (f g h : Hue → Int) :
    total (fun u => f u+g u-h u)=total f+total g-total h := by
  simp only [total]
  omega

theorem send {E : Hue → Hue → Prop} {p q : Hue → Int} (h : Fair E p q)
    (p0 : ∀ a, p a≠0) (q0 : ∀ b, q b≠0) :
    ∃ W, Flows E p q W := by
  obtain ⟨X,Y,f,g,j⟩ := Grayjay.reps h p0 q0
  let A := fun u => Classical.choose (path (g u))
  let B := fun v => Classical.choose (path (f v))
  have a (u : Hue) : Route E u (Y u) (A u) := Classical.choose_spec (path (g u))
  have b (v : Hue) : Route E (X v) v (B v) := Classical.choose_spec (path (f v))
  let C := fun v => A (X v)
  refine ⟨fun x y => mix p A x y+mix q B x y-mix q C x y,?_,?_,?_⟩
  · intro x y t
    have u (l : Hue) := (a l).1 x y t
    have v (l : Hue) := (b l).1 x y t
    simp only [mix,C,u,v,Int.mul_zero,total,Int.add_zero,Int.sub_self]
  · intro x
    have r (u : Hue) := (a u).2.1 x
    have s (v : Hue) := (b v).2.1 x
    rw [split3,rows,rows,rows]
    simp only [C,r,s,Grayjay.read]
    omega
  intro y
  have u (l : Hue) := (a l).2.2 y
  have v (l : Hue) := (b l).2.2 y
  have w := h (fun l => point (Y l) y) (fun l => point (Y (X l)) y)
    (fun i k t => by rw [j i k t])
  rw [split3,cols,cols,cols]
  simp only [C,u,v,Grayjay.read]
  omega

end Ternary.Rockjay
