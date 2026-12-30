import Ternary.KitefinchSearch

/-! Exactness of the search on all suffix lists. -/
namespace Ternary.Kitefinch
open Lower Chart
set_option maxHeartbeats 6100000
set_option maxRecDepth 6106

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

def narrowEnough (n : Nat) : List (Sheet d) → Bool
  | [] => true
  | e::Z => !excess e n [] (e::Z) && narrowEnough n Z

theorem narrow_iff (n : Nat) (Z : List (Sheet d)) :
    narrowEnough n Z=true ↔ Width n Z := by
  induction Z with
  | nil => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | cons e Z ih =>
    rw [narrowEnough,Bool.and_eq_true_iff,ih,Width]
    apply and_congr _ Iff.rfl
    constructor
    · intro b k r h w y
      apply Classical.byContradiction
      intro z
      have t := (excess_iff h n [] (e::Z)).mpr
        ⟨w,⟨y,by simp⟩,z⟩
      simp [t] at b
    intro g
    cases j : excess e n [] (e::Z) with
    | false => rfl
    | true =>
      obtain ⟨k,r,h⟩ := frame_of e
      obtain ⟨w,t,z⟩ := (excess_iff h _ _ _).mp j
      exact False.elim (z (g h w t.1))

end Ternary.Kitefinch
