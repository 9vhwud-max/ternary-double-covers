import Ternary.XenopsSplit
import Ternary.RollerCover

/-! Inner and outer parts of a template on a larger coordinate frame. -/
namespace Ternary.Silvercap
open Lower Chart
set_option maxHeartbeats 6000000
set_option maxRecDepth 6006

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

variable {r : Frame d k}

/-- The moving coordinates of e are a subset of those retained by r. -/
def Within : {d k : Nat} → Frame d k → Sheet d → Prop
  | _, _, .nil, _ => True
  | _, _, .lock r, e => e.1≠none ∧ Within r e.2
  | _, _, .pass r, e => Within r e.2

/-- Forget every prescription in the retained coordinates. -/
def widen : {d k : Nat} → Frame d k → Sheet d → Sheet d
  | _, _, .nil, _ => ()
  | _, _, .lock r, e => (e.1,widen r e.2)
  | _, _, .pass r, e => (none,widen r e.2)

def insideForm : {d k : Nat} → Frame d k → Sheet d → Sheet k
  | _, _, .nil, _ => ()
  | _, _, .lock r, e => insideForm r e.2
  | _, _, .pass r, e => (e.1,insideForm r e.2)

theorem wider_shape (h : Within r e) : Shape r (widen r e) := by
  induction r with
  | nil => trivial
  | lock r ih => exact ⟨h.1,ih h.2⟩
  | pass r ih => exact ⟨rfl,ih h⟩

theorem wider_side (r : Frame d k) (a : Obeys e b) : Obeys (widen r e) b := by
  induction r with
  | nil => trivial
  | lock r ih => exact ⟨a.1,ih a.2⟩
  | pass r ih => exact ⟨(by intro s v;cases v),ih a.2⟩

theorem inner_match (r : Frame d k) (a : Matches e b) :
    Matches (insideForm r e) (trim r b) := by
  induction r with
  | nil => trivial
  | lock r ih => exact ih a.2
  | pass r ih => exact ⟨a.1,ih a.2⟩

theorem outer_shadow (r : Frame d k) (a : Shadow e w) :
    Shadow (widen r e) w := by
  induction r with
  | nil => trivial
  | lock r ih => exact ⟨a.1,ih a.2⟩
  | pass r ih => exact ⟨(by intro s v;cases v),ih a.2⟩

end Ternary.Silvercap
