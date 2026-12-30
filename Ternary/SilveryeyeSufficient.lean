import Ternary.SilveryeyeTransfer

/-! A sufficient local certificate not requiring projected mixedness. -/
namespace Ternary.Silveryeye
open Lower Chart
set_option maxHeartbeats 5500000
set_option maxRecDepth 5506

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

variable {r : Frame d k}

theorem local_comparison (l : ∀ y, 1≤points V M y)
    (u : ∀ C∈V, Transfer r w C) :
    view r w (demand V) ≤ view r w (funds V M) := by
  obtain ⟨U,q,j⟩ := lift_groups V M u
  let P := cutList r w M
  have a (x) : 1≤points U P x := by
    rw [←(j x).1];exact l _
  have f : (fun x => demand V (plug r w x))=demand U := funext (fun x => (j x).2.2)
  have g : (fun x => funds V M (plug r w x))=funds U P := funext (fun x => (j x).2.1)
  unfold view
  rw [f,g]
  exact local_budget q a

theorem transfer_bound {Z : List (Sheet d)} (a : Coherent Z)
    (l : ∀ y, 1≤points V M y)
    (u : ∀ e∈Z, ∀ {k} {r : Frame d k}, Shape r e →
      ∀ w, Shadow e w → ∀ C∈V, Transfer r w C)
    (v : ∀ w, (∀ e∈Z, ¬Shadow e w) → demand V w≤funds V M w) :
    2^d+Greylag.groups V≤V.flatten.length+M.length := by
  refine gluing_bound a ?_ v
  intro e m
  obtain ⟨k,r,p⟩ := frame_of e
  exact ⟨k,r,p,fun w q => local_comparison l (u e m p w q)⟩

end Ternary.Silveryeye
