import Ternary.GoldenthroatOverlap

/-! Integrate different frames without counting a window twice. -/
namespace Ternary.Goldenthroat
open Lower Chart
set_option maxHeartbeats 5480000
set_option maxRecDepth 5486

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d k : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Ravenhawk
open Fairyfly
open Bandbird
open Hihi
open Monarchfly

variable {Z : List (Sheet d)} {P : Window d → Prop} {g h : Window d → Nat}

def Local (e : Sheet d) (g h : Window d → Nat) : Prop :=
  ∃ k, ∃ r : Frame d k, Shape r e ∧ ∀ w, Shadow e w → view r w g ≤ view r w h

theorem assemble (a : Coherent Z) (u : Closed Z P)
    (q : ∀ e∈Z, Local e g h)
    (v : ∀ w, P w → (∀ e∈Z, ¬Shadow e w) → g w≤h w) :
    census 1 1 (onSet P g)≤census 1 1 (onSet P h) := by
  induction Z generalizing P with
  | nil =>
    apply census_mono
    intro w
    by_cases b : P w
    · simpa [onSet,b] using v w b (by simp)
    simp [onSet,b]
  | cons e Z ih =>
    obtain ⟨k,r,p,l⟩ := q e List.mem_cons_self
    have f : Saturated r (fun w => P w ∧ Shadow e w) := by
      intro w x
      by_cases b : Shadow e w
      · exact and_congr (u e List.mem_cons_self p w b x) (shadow_fixed p w x)
      simp [shadow_fixed p w x,b]
    have t := on_faces r f (fun w m => l w m.2)
    have c : Coherent Z := fun i j s y =>
      a i (List.mem_cons_of_mem _ j) s (List.mem_cons_of_mem _ y)
    have z := ih c (remove a u) (fun i j => q i (List.mem_cons_of_mem _ j))
      (fun w n b => v w n.1 (by
        intro i m
        rcases List.mem_cons.mp m with rfl|m
        · exact n.2
        exact b _ m))
    rw [separate_sum P (Shadow e) g,separate_sum P (Shadow e) h]
    exact Nat.add_le_add t z

theorem glue (a : Coherent Z) (q : ∀ e∈Z, Local e g h)
    (v : ∀ w, (∀ e∈Z, ¬Shadow e w) → g w≤h w) :
    census 1 1 g≤census 1 1 h := by
  have r : Closed Z (fun _ => True) := by intro _ _ _ _ _ _ _ _;rfl
  have m := assemble a r q (fun w _ => v w)
  have k (f : Window d → Nat) : onSet (fun _ => True) f=f := by
    funext w;simp [onSet]
  simpa only [k] using m

end Ternary.Goldenthroat
