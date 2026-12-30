import Ternary.RavenhawkShadow

/-! Separating the fixed-slot trace factor from the movable slots. -/
namespace Ternary.Fairyfly
open Lower Chart
set_option maxHeartbeats 5440000
set_option maxRecDepth 5446

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d k : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Ravenhawk

variable {r : Frame d k}

def factor : {d k : Nat} → Frame d k → Window d → Box d → Nat
  | _, _, .nil, _, _ => 1
  | _, _, .lock r, w, b => overlap w.1 b.1 * factor r w.2 b.2
  | _, _, .pass r, w, b => factor r w.2 b.2

theorem product (r : Frame d k) (w : Window d) (x : Window k) (b : Box d) :
    vol (plug r w x) b=factor r w b * vol x (trim r b) := by
  induction r with
  | nil => rfl
  | lock r ih =>
    change overlap w.1 b.1 * vol (plug r w.2 x) b.2 =
      (overlap w.1 b.1 * factor r w.2 b.2)*vol x (trim r b.2)
    rw [ih,Nat.mul_assoc]
  | pass r ih =>
    change overlap x.1 b.1 * vol (plug r w.2 x.2) b.2 =
      factor r w.2 b.2 * (overlap x.1 b.1 *vol x.2 (trim r b.2))
    rw [ih,Nat.mul_left_comm]

def kept (r : Frame d k) (w : Window d) (b : Box d) :=
  decide (factor r w b%2=1)

def cutList (r : Frame d k) (w : Window d) (A : List (Box d)) :=
  (A.filter (kept r w)).map (trim r)

theorem keep_mark (r : Frame d k) (w : Window d) (x : Window k) (b : Box d) :
    mark (plug r w x) b = if kept r w b then mark x (trim r b) else 0 := by
  unfold mark kept
  rw [product,Nat.mul_mod]
  by_cases a : factor r w b%2=1
  · simp [a]
  simp [show factor r w b%2=0 by omega]

end Ternary.Fairyfly
