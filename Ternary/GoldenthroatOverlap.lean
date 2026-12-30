import Ternary.MonarchflyDomains

/-! The exact compatibility requirement is confined to actual overlaps. -/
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

/-- The two templates must give the same movable coordinates if they overlap. -/
def Links (e f : Sheet d) : Prop :=
  ∀ {k} {r : Frame d k}, Shape r e →
    ∀ w, Shadow e w → Shadow f w → Shape r f

def Coherent (Z : List (Sheet d)) := ∀ e∈Z, ∀ f∈Z, Links e f

theorem simultaneous {r : Frame d k} (p : Shape r e) (l : Links e f)
    (a : Shadow e w) (x : Window k) :
    Shadow f (plug r w x) ↔ Shadow f w := by
  have u := (shadow_fixed p w x).mpr a
  constructor
  · intro v
    exact (shadow_fixed (l p _ u v) w x).mp v
  · intro b
    exact (shadow_fixed (l p _ a b) w x).mpr b

def Closed (Z : List (Sheet d)) (P : Window d → Prop) : Prop :=
  ∀ e∈Z, ∀ {k} {r : Frame d k}, Shape r e → ∀ w,
    Shadow e w → ∀ x, P (plug r w x) ↔ P w

theorem remove {Z : List (Sheet d)} {P : Window d → Prop}
    (h : Coherent (e::Z)) (u : Closed (e::Z) P) :
    Closed Z (fun w => P w ∧ ¬Shadow e w) := by
  intro f m k r p w a x
  have t := List.mem_cons_of_mem e m
  exact and_congr (u f t p w a x)
    (not_congr (simultaneous p (h f t e List.mem_cons_self) a x))

end Ternary.Goldenthroat
