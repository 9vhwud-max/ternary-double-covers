import Ternary.HihiMarks

/-! Integrating a face comparison on the full window product. -/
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

variable {r : Frame d k} {g h : Window d → Nat}

def restrictTo (g : Window (d+1) → Nat) (u : Cut) (w : Window d) := g (u,w)

theorem full_split (g : Window (d+1) → Nat) :
    census 1 1 g=census 1 1 (restrictTo g none)+
       (census 1 1 (restrictTo g (some 0))+census 1 1 (restrictTo g (some 1))+
        census 1 1 (restrictTo g (some 2))) := by
  rw [census]
  simp only [Nat.one_mul,census_add]
  rfl

theorem view_lock (r : Frame d k) (g : Window (d+1) → Nat) (w : Window d) (u : Cut) :
    view (.lock r) (u,w) g=view r w (restrictTo g u) := rfl

def foldColumn (g : Window (d+1) → Nat) (w : Window d) : Nat :=
  g (none,w)+(g (some 0,w)+g (some 1,w)+g (some 2,w))

theorem view_pass (r : Frame d k) (g : Window (d+1) → Nat) (w : Window d) (u : Cut) :
    view (.pass r) (u,w) g=view r w (foldColumn g) := by
  unfold view
  rw [census]
  simp only [Nat.one_mul];rfl

theorem integrate (r : Frame d k) (l : ∀ w, view r w g ≤ view r w h) :
    census 1 1 g ≤ census 1 1 h := by
  induction r with
  | nil => exact l ()
  | lock r ih =>
    have a (u : Cut) : census 1 1 (restrictTo g u) ≤ census 1 1 (restrictTo h u) :=
      ih (fun w => by simpa only [view_lock] using l (u,w))
    rw [full_split,full_split h]
    exact Nat.add_le_add (a _) (Nat.add_le_add (Nat.add_le_add (a _) (a _)) (a _))
  | pass r ih =>
    have a : census 1 1 (foldColumn g)≤census 1 1 (foldColumn h) :=
      ih (fun w => by simpa only [view_pass] using l (none,w))
    simp only [census,Nat.one_mul]
    exact a

end Ternary.Monarchfly
