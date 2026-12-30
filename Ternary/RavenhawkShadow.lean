import Ternary.RavenhawkFrame

/-! The marked shadow and its movable coordinates. -/
namespace Ternary.Ravenhawk
open Lower Chart
set_option maxHeartbeats 5430000
set_option maxRecDepth 5436

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d k : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}

variable {r : Frame d k}

/-- Every fixed slot must be marked; a singleton now permits a star. -/
def Shadow : {d : Nat} → Sheet d → Window d → Prop
  | 0, _, _ => True
  | _+1, e, w =>
    (∀ s, e.1=some s → shows w.1 s=1) ∧ Shadow e.2 w.2

theorem shadow_fixed (p : Shape r e) (w : Window d) (x : Window k) :
    Shadow e (plug r w x) ↔ Shadow e w := by
  induction r with
  | nil => exact Iff.rfl
  | lock r ih => exact and_congr Iff.rfl (ih p.2 _ _)
  | pass r ih =>
    rw [Shadow,Shadow,plug]
    simp [p.1,ih p.2 w.2 x.2]

theorem trim_pair (p : Shape r e) (m : Matches e b) : AllPair (trim r b) := by
  induction r with
  | nil => trivial
  | lock r ih => exact ih p.2 m.2
  | pass r ih =>
    have a := m.1
    rw [trim]
    cases v : b.1 with
    | one t => simp [v,p.1,isPair] at a
    | omitOne t => exact ih p.2 m.2

end Ternary.Ravenhawk
