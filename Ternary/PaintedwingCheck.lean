import Ternary.PaintedwingTouch

/-! Checking exactly the agreement on latent free coordinates. -/
namespace Ternary.Paintedwing
open Lower Chart
set_option maxHeartbeats 5530000
set_option maxRecDepth 5536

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

def sameFree : {d : Nat} → Sheet d → Sheet d → Bool
  | 0, _, _ => true
  | _+1, e, f => (e.1.isSome == f.1.isSome) && sameFree e.2 f.2

theorem read_shape {r : Frame d k} (h : Shape r e) :
    sameFree e f=true ↔ Shape r f := by
  induction r with
  | nil => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | lock r ih =>
    rw [sameFree,Bool.and_eq_true_iff,Shape,ih h.2]
    have z := h.1
    cases a : e.1 with
    | none => exact False.elim (z a)
    | some s => cases f.1 <;> simp
  | pass r ih =>
    rw [sameFree,Bool.and_eq_true_iff,Shape,ih h.2,h.1]
    cases f.1 <;> simp

def accepts (e f : Sheet d) : Bool := !(touches e f) || sameFree e f

theorem accepts_iff (e f : Sheet d) : accepts e f=true ↔ Links e f := by
  unfold accepts
  constructor
  · intro a k r p w b c
    have u := (touches_iff e f).mpr ⟨w,b,c⟩
    exact (read_shape p).mp (by simpa [u] using a)
  intro h
  cases u : touches e f with
  | false => rfl
  | true =>
    obtain ⟨w,b,c⟩ := (touches_iff e f).mp u
    obtain ⟨k,r,p⟩ := frame_of e
    simpa using (read_shape p).mpr (h p w b c)

def checkList (Z : List (Sheet d)) := Z.all (fun e => Z.all (accepts e))

theorem check_iff (Z : List (Sheet d)) : checkList Z=true ↔ Coherent Z := by
  simp only [checkList,List.all_eq_true,accepts_iff,Coherent]

end Ternary.Paintedwing
