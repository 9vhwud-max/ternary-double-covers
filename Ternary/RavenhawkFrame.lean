import Ternary.BrushturkeyBound

/-! An arbitrary set of coordinates retained in a local test. -/
namespace Ternary.Ravenhawk
open Lower Chart
set_option maxHeartbeats 5430000
set_option maxRecDepth 5436

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d k : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}

/-- A frame has k movable coordinates in ambient dimension d. -/
inductive Frame : Nat → Nat → Type
  | nil : Frame 0 0
  | lock {n j : Nat} : Frame n j → Frame (n+1) j
  | pass {n j : Nat} : Frame n j → Frame (n+1) (j+1)

def Shape : {d k : Nat} → Frame d k → Sheet d → Prop
  | _, _, .nil, _ => True
  | _, _, .lock r, e => e.1≠none ∧ Shape r e.2
  | _, _, .pass r, e => e.1=none ∧ Shape r e.2

def plug : {d k : Nat} → Frame d k → Window d → Window k → Window d
  | _, _, .nil, _, _ => ()
  | _, _, .lock r, w, x => (w.1, plug r w.2 x)
  | _, _, .pass r, w, x => (x.1, plug r w.2 x.2)

def trim : {d k : Nat} → Frame d k → Box d → Box k
  | _, _, .nil, _ => ()
  | _, _, .lock r, b => trim r b.2
  | _, _, .pass r, b => (b.1, trim r b.2)

theorem frame_of (e : Sheet d) : ∃ k, ∃ r : Frame d k, Shape r e := by
  induction d with
  | zero => exact ⟨0,.nil,trivial⟩
  | succ d ih =>
    obtain ⟨k,r,p⟩ := ih e.2
    by_cases h : e.1=none
    · exact ⟨k+1,.pass r,h,p⟩
    exact ⟨k,.lock r,h,p⟩

theorem representative (r : Frame d k) (w : Window d) : ∃ x, plug r w x=w := by
  induction r with
  | nil => exact ⟨(),by cases w;rfl⟩
  | lock r ih =>
    obtain ⟨x,a⟩ := ih w.2
    exact ⟨x,by rw [plug,a];rfl⟩
  | pass r ih =>
    obtain ⟨x,a⟩ := ih w.2
    exact ⟨(w.1,x),by simp [plug,a];rfl⟩

end Ternary.Ravenhawk
