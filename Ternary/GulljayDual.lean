import Ternary.CopperjayCriterion

/-! Every matrix witness balances the total mass of each component. -/
namespace Ternary.Gulljay
open Cycle Lift
set_option maxHeartbeats 7370000
set_option maxRecDepth 7376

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

theorem test {E : Hue → Hue → Prop} {W : Square} {p q : Hue → Int}
    (h : Flows E p q W) : Fair E p q := by
  intro A B t
  have eq (x y : Hue) : W x y*A x=W x y*B y := by
    by_cases e : E x y
    · rw [h.1 x y e,Int.zero_mul,Int.zero_mul]
    rw [t x y e]
  have l (x : Hue) : total (fun y => W x y*A x)=p x*A x := by
    rw [←h.2.1 x]
    simp only [total,Int.add_mul]
  have r (y : Hue) : total (fun x => W x y*B y)=q y*B y := by
    rw [←h.2.2 y]
    simp only [total,Int.add_mul]
  have a := Stonjay.exchange (fun x y => W x y*B y)
  have s : (fun x => total (fun y => W x y*B y))=(fun x => p x*A x) := by
    funext x
    simp only [←eq,l]
  rw [s,show (fun y => total (fun x => W x y*B y))=(fun y => q y*B y) from funext r] at a
  exact a

theorem necessary {p q : Bias} {E : Hue → Hue → Prop} {Q : Square}
    (m : Margins Q) (h : ∀ x y, E x y → Q x y=tilt p x*tilt q y) :
    BalancedPair p q E := by
  apply test (W:=fun x y => tilt p x*tilt q y-Q x y)
  refine ⟨fun x y t => by simp only [h x y t,Int.sub_self],?_,?_⟩
  · intro x
    have t := m.1 x
    have v := tilt_mass q
    simp only [total,rowMass] at t v ⊢
    grind
  intro y
  have t := m.2 y
  have v := tilt_mass p
  simp only [total,rowMass] at t v ⊢
  grind

end Ternary.Gulljay
