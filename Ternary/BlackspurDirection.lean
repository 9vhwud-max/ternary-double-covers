import Ternary.SilvercapEntry

/-! One-sided compatibility on intersecting shadows. -/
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

variable {r : Frame d k}

/-- Every retained coordinate is movable in e. -/
def Sweeps : {d k : Nat} → Frame d k → Sheet d → Prop
  | _, _, .nil, _ => True
  | _, _, .lock r, e => Sweeps r e.2
  | _, _, .pass r, e => e.1=none ∧ Sweeps r e.2

theorem sweeps_preserves (p : Sweeps r e) (w : Window d) (x : Window k) :
    Shadow e (plug r w x) ↔ Shadow e w := by
  induction r with
  | nil => exact Iff.rfl
  | lock r ih => exact and_congr Iff.rfl (ih p _ _)
  | pass r ih =>
    rw [Shadow,Shadow,plug]
    simp [p.1,ih p.2 w.2 x.2]

/-- Only an earlier intersecting shadow has to remain invariant. -/
def Before (e f : Sheet d) :=
  ∀ {k} {r : Frame d k}, Shape r f →
    ∀ w, Shadow f w → Shadow e w → Sweeps r e

theorem invariant (p : Shape r f) (l : Before e f) (a : Shadow f w)
    (x : Window k) : Shadow e (plug r w x) ↔ Shadow e w := by
  have u := (shadow_fixed p w x).mpr a
  constructor
  · intro h
    exact (sweeps_preserves (l p _ u h) w x).mp h
  · intro h
    exact (sweeps_preserves (l p _ a h) w x).mpr h

def Cascade (Z : List (Sheet d)) := Z.Pairwise Before

theorem remainder {Z : List (Sheet d)} {P : Window d → Prop}
    (h : Cascade (e::Z)) (u : Closed (e::Z) P) :
    Closed Z (fun w => P w ∧ ¬Shadow e w) := by
  intro f m k r p w a x
  have t := List.mem_cons_of_mem e m
  exact and_congr (u f t p w a x)
    (not_congr (invariant p ((List.pairwise_cons.mp h).1 f m) a x))

end Ternary.Blackspur
