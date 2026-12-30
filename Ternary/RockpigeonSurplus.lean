import Ternary.RockpigeonWidth

/-! Arbitrarily many global labels with bounded local width. -/
namespace Ternary.Rockpigeon
open Lower Chart
set_option maxHeartbeats 6070000
set_option maxRecDepth 6076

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

theorem width_four (m : Mixed V.flatten M) (s : Solid V) (h : Assigned Z V)
    (a : Cascade Z) (v : Width 4 Z) :
    2^d+Greylag.groups V≤V.flatten.length+M.length := by
  have t : Available 4 1 1 := fun _ b => four_rate b
  simpa only [Nat.one_mul] using cascade_bound m s h a (rolls_of_width t v)

theorem width_five (m : Mixed V.flatten M) (s : Solid V) (h : Assigned Z V)
    (a : Cascade Z) (v : Width 5 Z) :
    5*2^d+2*Greylag.groups V≤5*(V.flatten.length+M.length) := by
  have t : Available 5 5 2 := fun _ b => fifth_rate b
  exact cascade_bound m s h a (rolls_of_width t v)

theorem width_strict (m : Mixed V.flatten M) (s : Solid V) (h : Assigned Z V)
    (a : Cascade Z) (v : Width 5 Z) (t : 0<Greylag.groups V) :
    2^d<V.flatten.length+M.length := by
  have := width_five m s h a v
  omega

end Ternary.Rockpigeon
