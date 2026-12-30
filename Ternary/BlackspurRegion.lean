import Ternary.BlackspurDirection

/-! Compare only unassigned faces in the current shadow. -/
namespace Ternary.Blackspur
open Lower Chart
set_option maxHeartbeats 6010000
set_option maxRecDepth 6016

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

variable {Z : List (Sheet d)} {P : Window d → Prop} {g h : Window d → Nat}

/-- Later local comparisons are not requested on already assigned faces. -/
def Checks (g h : Window d → Nat) : List (Sheet d) → (Window d → Prop) → Prop
  | [], P => ∀ w, P w → g w ≤ h w
  | e::Z, P =>
    (∃ k, ∃ r : Frame d k, Shape r e ∧
      ∀ w, P w → Shadow e w → view r w g ≤ view r w h) ∧
    Checks g h Z (fun w => P w ∧ ¬Shadow e w)

theorem add_region (a : Cascade Z) (u : Closed Z P) (q : Checks g h Z P) :
    census 1 1 (onSet P g)≤census 1 1 (onSet P h) := by
  induction Z generalizing P with
  | nil =>
    apply census_mono
    intro w
    rw [Checks] at q
    by_cases b : P w
    · simpa [onSet,b] using q w b
    simp [onSet,b]
  | cons e Z ih =>
    rw [Checks] at q
    obtain ⟨⟨k,r,p,l⟩,y⟩ := q
    have f : Saturated r (fun w => P w ∧ Shadow e w) := by
      intro w x
      by_cases b : Shadow e w
      · exact and_congr (u e List.mem_cons_self p w b x) (shadow_fixed p w x)
      simp [shadow_fixed p w x,b]
    have t := on_faces r f (fun w m => l w m.1 m.2)
    have z := ih (List.pairwise_cons.mp a).2 (remainder a u) y
    rw [separate_sum P (Shadow e) g,separate_sum P (Shadow e) h]
    exact Nat.add_le_add t z

theorem ordered_sum (a : Cascade Z) (q : Checks g h Z (fun _ => True)) :
    census 1 1 g≤census 1 1 h := by
  have r : Closed Z (fun _ => True) := by intro _ _ _ _ _ _ _ _;rfl
  have m := add_region a r q
  have k (f : Window d → Nat) : onSet (fun _ => True) f=f := by
    funext w;simp [onSet]
  simpa only [k] using m

end Ternary.Blackspur
