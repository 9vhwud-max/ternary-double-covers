import Ternary.PaintedwingCheck

/-! Measuring a disagreement of the legacy suffix test. -/
namespace Ternary.Forestking
open Lower Chart
set_option maxHeartbeats 5540000
set_option maxRecDepth 5546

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
open Paintedwing

/-- Count slots free in the first two templates but fixed in the last. -/
def forks : {d : Nat} → Sheet d → Sheet d → Sheet d → Nat
  | 0, _, _, _ => 0
  | _+1, e, f, g => (if e.1=none ∧ f.1=none ∧ g.1≠none then 1 else 0) +
      forks e.2 f.2 g.2

def cap (p q : Bool) := if p=true ∧ q=true then 0 else 1

theorem cap_decrease (p q : Bool) (s t : Option Side) :
    cap (encountered p s) (encountered q t)≤cap p q := by
  cases p <;> cases q <;> cases s <;> cases t <;> simp [encountered,cap]

theorem fork_zero (e f : Sheet d) : forks e f f=0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [forks,ih]
    split
    · next h => exact False.elim (h.2.2 h.2.1)
    rfl

theorem first_fork {e f g : Sheet (d+1)} {p q : Bool}
    (a : Agree p e q f) (b : e.1=none ∧ f.1=none ∧ g.1≠none)
    (z : cap p q=0) : forks g f e=0 := by
  have u : p=true ∧ q=true := by
    unfold cap at z;split at z
    · assumption
    contradiction
  have w := a.1 u.1 u.2 b.1 b.2.1
  rw [forks,w,fork_zero]
  simp [b.2.2]

end Ternary.Forestking
