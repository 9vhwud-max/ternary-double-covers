import Ternary.PinejayEdges

/-! Interpolation along paths of missing cells without a length bound. -/
namespace Ternary.Pinejay
open Cycle Lift
set_option maxHeartbeats 7240000
set_option maxRecDepth 7246

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total)
open Waterjay (coord)
open Marshjay Larkjay
variable {d k : Nat}
open Greenjay
open Inkbird (Square Margins)
open Amberjay
open Windjay Fernjay
open Dustjay
open Cloudjay
open Mossjay

theorem step {E : Hue → Hue → Prop} {a b c r : Hue}
    (p : Able E a r) (q : Able E c b) (s : Able E c r) : Able E a b := by
  obtain ⟨P,hP,mP⟩ := p
  obtain ⟨Q,hQ,mQ⟩ := q
  obtain ⟨S,hS,mS⟩ := s
  let W := fun u v => stripe a c u*stripe b r v+P u v+Q u v-S u v
  refine ⟨W,⟨?_,?_⟩,?_⟩
  · intro u
    have t := stripe_zero b r
    have i := hP.1 u
    have j := hQ.1 u
    have l := hS.1 u
    simp only [W,total] at *
    grind
  · intro v
    have t := stripe_zero a c
    have i := hP.2 v
    have j := hQ.2 v
    have l := hS.2 v
    simp only [W,total] at *
    grind
  intro u v e
  dsimp only [W]
  rw [stripe_mark,mP u v e,mQ u v e,mS u v e]
  omega

theorem route {E : Hue → Hue → Prop} {a b : Hue} (h : Connected E a b) :
    Able E a b := by
  classical
  let A := fun u => decide (u=a ∨ ∃ r, Able E a r ∧ Able E u r)
  let B := fun v => decide (Able E a v)
  have s : Compatible E A B := by
    intro u v p
    have t := blank p
    have equiv : (u=a ∨ ∃ r, Able E a r ∧ Able E u r) ↔ Able E a v := by
      constructor
      · rintro (rfl|⟨r,l,m⟩)
        · exact t
        exact step l t m
      intro f
      exact .inr ⟨v,f,t⟩
    simp only [A,B,equiv]
  have n := h A B s
  have m : B b=true := n.symm.trans (by simp [A])
  exact of_decide_eq_true m

end Ternary.Pinejay
