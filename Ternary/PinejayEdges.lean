import Ternary.MossjayReward

/-! Binary potentials and elementary signed rectangles. -/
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

/-- Equality of two binary potentials on all missing cells of a projection. -/
def Compatible (E : Hue → Hue → Prop) (A B : Hue → Bool) :=
  ∀ u v, ¬E u v → A u=B v

def Connected (E : Hue → Hue → Prop) (a b : Hue) :=
  ∀ A B, Compatible E A B → A a=B b

def Able (E : Hue → Hue → Prop) (a b : Hue) :=
  ∃ Q : Square, Margins Q ∧ ∀ u v, E u v → Q u v=mark a b u v

theorem blank {E : Hue → Hue → Prop} {a b : Hue} (h : ¬E a b) : Able E a b := by
  refine ⟨fun _ _ => 0,⟨fun _ => rfl,fun _ => rfl⟩,?_⟩
  intro u v t
  have p : ¬(u=a ∧ v=b) := by grind
  simp [mark,p]

def stripe (a c x : Hue) : Int := Inkbird.point a x-Inkbird.point c x

theorem stripe_zero (a c : Hue) : total (stripe a c)=0 := by revert a c; decide

theorem stripe_mark (a b c r u v : Hue) :
    stripe a c u*stripe b r v=
      mark a b u v-mark a r u v-mark c b u v+mark c r u v := by
  have p (s t : Hue) :
      mark s t u v=Inkbird.point s u*Inkbird.point t v := by
    by_cases x : u=s <;> by_cases y : v=t <;> simp [mark,Inkbird.point,x,y]
  simp only [p,stripe]
  grind

end Ternary.Pinejay
