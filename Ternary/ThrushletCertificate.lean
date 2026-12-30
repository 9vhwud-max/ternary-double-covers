import Ternary.ThrushletOriented

/-! Exact certificate for local width and directed overlap. -/
namespace Ternary.Thrushlet
open Lower Chart
set_option maxHeartbeats 6110000
set_option maxRecDepth 6116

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
open Blackspur
variable {p q : Nat} {r : Frame d k} {Z : List (Sheet d)}
open Hookbill
open Kingquail
open Pygmyowl
variable {T : List (Sheet d)} {P : Window d → Prop}
open Sharpwing
open Bronzewing
open Rockpigeon
open Paintedwing
variable {n : Nat}
open Rufftail
open Lancebill
open Kitefinch

def test (n : Nat) (Z : List (Sheet d)) := oriented Z && narrowEnough n Z

theorem test_iff (n : Nat) (Z : List (Sheet d)) :
    test n Z=true ↔ Cascade Z ∧ Width n Z := by
  rw [test,Bool.and_eq_true_iff,oriented_iff,narrow_iff]

theorem accept_four (m : Mixed V.flatten M) (s : Solid V) (h : Assigned Z V)
    (a : test 4 Z=true) : 2^d+Greylag.groups V≤V.flatten.length+M.length := by
  obtain ⟨u,v⟩ := (test_iff _ _).mp a
  exact width_four m s h u v

theorem accept_five (m : Mixed V.flatten M) (s : Solid V) (h : Assigned Z V)
    (a : test 5 Z=true) : 5*2^d+2*Greylag.groups V≤5*(V.flatten.length+M.length) := by
  obtain ⟨u,v⟩ := (test_iff _ _).mp a
  exact width_five m s h u v

end Ternary.Thrushlet
