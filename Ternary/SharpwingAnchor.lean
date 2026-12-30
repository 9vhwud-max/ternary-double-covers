import Ternary.PygmyowlCredit

/-! A second, independent family of anchor shadows. -/
namespace Ternary.Sharpwing
open Lower Chart
set_option maxHeartbeats 6050000
set_option maxRecDepth 6056

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d k : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Ravenhawk
open Fairyfly
open Bandbird
open Hihi
open Monarchfly
open Goldenthroat
open Pinkwing
open Silveryeye
open Russetwing
open Bluebird
open Silvercap
open Blackspur
variable {p q : Nat} {r : Frame d k} {Z : List (Sheet d)}
open Hookbill
open Kingquail
open Pygmyowl
variable {T : List (Sheet d)} {P : Window d → Prop}

def Assigned (T : List (Sheet d)) (V : List (List (Box d))) :=
  ∀ C∈V, ∃ e∈T, Starchaser.Fit e C

theorem assigned_suitable (a : Assigned T V) : Templates T V := by
  intro C m
  obtain ⟨e,s,h⟩ := a C m
  exact ⟨e,s,suitable_of_fit h⟩

/-- Class membership is checked only for the forms reached by the present face. -/
def Pass (p q : Nat) (T : List (Sheet d)) (r : Frame d k) (w : Window d) :=
  ∃ U : List (Box k) → Prop, Rate p q U ∧ U [] ∧
    ∀ e∈T, Reaches r w e →
      Within r e ∧ ∀ C, Starchaser.Fit (insideForm r e) C → U C

theorem paid_face (a : Assigned T V) (s : Solid V) (l : ∀ x, 1≤points V M x)
    (h : Pass p q T r w) :
    view r w (ask p q V)≤view r w (offer p V M) := by
  obtain ⟨U,t,u,z⟩ := h
  apply by_template l s t u
  intro C m
  obtain ⟨e,b,c⟩ := a C m
  refine ⟨e,(suitable_of_fit c).1,fun y => ?_⟩
  obtain ⟨g,j⟩ := z e b y
  exact ⟨g,j _ (inherit_match r c)⟩

/-- The anchor list and the template list are independent. -/
def Atlas (p q : Nat) (T : List (Sheet d)) :
    List (Sheet d) → (Window d → Prop) → Prop
  | [], P => ∀ w, P w → ∀ f∈T, ¬Shadow f w
  | e::Z, P =>
    (∃ k, ∃ r : Frame d k, Shape r e ∧
      ∀ w, P w → Shadow e w → Pass p q T r w) ∧
    Atlas p q T Z (fun w => P w ∧ ¬Shadow e w)

end Ternary.Sharpwing
