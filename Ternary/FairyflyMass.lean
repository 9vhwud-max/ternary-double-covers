import Ternary.FairyflyFactor

/-! Exact mark mass on any face. -/
namespace Ternary.Fairyfly
open Lower Chart
set_option maxHeartbeats 5440000
set_option maxRecDepth 5446

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d k : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Ravenhawk

def charge (A : List (Box d)) (w : Window d) := total A (mark w)

theorem cut_marks (r : Frame d k) (w : Window d) (A : List (Box d)) (x : Window k) :
    charge A (plug r w x) = charge (cutList r w A) x := by
  unfold charge cutList
  induction A with
  | nil => rfl
  | cons b A ih =>
    cases p : kept r w b <;> simp [p,keep_mark,total_cons,ih]

theorem mark_mass (A : List (Box d)) :
    census 1 1 (charge A)=2^d*A.length := by
  unfold charge
  rw [census_total]
  simp only [mark,unit_marks,total_const]

def view (r : Frame d k) (w : Window d) (g : Window d → Nat) :=
  census 1 1 (fun x => g (plug r w x))

theorem view_marks (r : Frame d k) (w : Window d) (A : List (Box d)) :
    view r w (charge A)=2^k*(cutList r w A).length := by
  unfold view
  simp only [cut_marks]
  exact mark_mass _

end Ternary.Fairyfly
