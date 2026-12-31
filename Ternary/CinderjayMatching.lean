import Ternary.CinderjayLocked

/-! Equal masses can also be matched along paths of missing cells. -/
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

theorem agree {E : Hue → Hue → Prop} {a b : Hue} (s : Connected E a b)
    (A B : Hue → Int) (p : ∀ x y, ¬E x y → A x=B y) : A a=B b := by
  have t := s (fun x => decide (A x=A a)) (fun y => decide (B y=A a))
    (fun x y n => by simp only [p x y n])
  exact (of_decide_eq_true (show decide (B b=A a)=true from t.symm.trans (by simp))).symm

theorem rewrite_sum (a b : Hue) (A : Hue → Int) (z : Bool) :
    total (fun u => rowMass (heavy a) (heavy b) u*A u)=
      8*A a+4*A (alt a z)+4*A (alt a (!z)) := by
  rcases letters a with rfl|rfl|rfl <;> cases z <;>
    simp [total,rowMass,heavy,tilt,alt] <;> omega

def Matching (E : Hue → Hue → Prop) (a b : Hue) :=
  Connected E a b ∧ ∃ z : Bool, Connected E (alt a false) (alt b z) ∧
    Connected E (alt a true) (alt b (!z))

theorem matched {E : Hue → Hue → Prop} {a b : Hue} (t : Matching E a b) :
    BalancedPair (heavy a) (heavy b) E := by
  obtain ⟨m,z,r,s⟩ := t
  intro A B p
  rw [rewrite_sum _ _ _ false,rewrite_sum _ _ _ z,agree m A B p,
    agree r A B p,show (!false)=true from rfl,agree s A B p]

end Ternary.Cinderjay
