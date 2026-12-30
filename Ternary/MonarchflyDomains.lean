import Ternary.MonarchflyIntegral

/-! Restriction to unions of whole faces. -/
namespace Ternary.Monarchfly
open Lower Chart
set_option maxHeartbeats 5470000
set_option maxRecDepth 5476

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d k : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Ravenhawk
open Fairyfly
open Bandbird
open Hihi

variable {r : Frame d k} {g h : Window d → Nat} {P : Window d → Prop}

noncomputable def onSet (P : Window d → Prop) (g : Window d → Nat) (w : Window d) :=
  if P w then g w else 0

def Saturated (r : Frame d k) (P : Window d → Prop) :=
  ∀ w x, P (plug r w x) ↔ P w

theorem inside_view (a : Saturated r P) (g : Window d → Nat) (w : Window d) :
    view r w (onSet P g) = if P w then view r w g else 0 := by
  by_cases b : P w <;> simp [view,onSet,a w,b,census_const]

theorem on_faces (r : Frame d k) (a : Saturated r P)
    (l : ∀ w, P w → view r w g ≤ view r w h) :
    census 1 1 (onSet P g) ≤ census 1 1 (onSet P h) := by
  apply integrate r
  intro w
  rw [inside_view a,inside_view a]
  split
  · next p => exact l w p
  exact Nat.le_refl _

theorem separate_sum (P Q : Window d → Prop) (g : Window d → Nat) :
    census 1 1 (onSet P g) =
      census 1 1 (onSet (fun w => P w ∧ Q w) g)+
      census 1 1 (onSet (fun w => P w ∧ ¬Q w) g) := by
  rw [←census_add]
  apply congrArg (census 1 1)
  funext w
  by_cases q : Q w <;> simp [onSet,q]

end Ternary.Monarchfly
