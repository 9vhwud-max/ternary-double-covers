import Ternary.SootywingHeads

/-! Adding a common leading coordinate. -/
namespace Ternary.Leafbirdtail
open Lower Chart
set_option maxHeartbeats 6130000
set_option maxRecDepth 6136

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open Ravenhawk Fairyfly Bandbird Hihi Monarchfly Goldenthroat Pinkwing Silveryeye Russetwing
open Silvercap Blackspur Sharpwing Rockpigeon Paintedwing Rufftail
open scoped Classical
variable {d k j r : Nat} {e f : Sheet d} {A D M : List (Box d)} {V W : List (List (Box d))}
  {Z Y : List (Sheet d)} {w : Window d} {b : Box d} {x : Point d} {mode : Bool}
open Sootywing

def placeBox (s : Side) (b : Box d) : Box (d+1) := (s,b)
def placeForm (s : Side) (e : Sheet d) : Sheet (d+1) := (some s,e)
def placeAll (s : Side) (A : List (Box d)) := A.map (placeBox s)
def placeRows (s : Side) (V : List (List (Box d))) := V.map (placeAll s)
def placeLabels (s : Side) (Z : List (Sheet d)) := Z.map (placeForm s)

theorem join_tally (A M : List (Box d)) (x : Point d) :
    tally (A++M) x=tally A x+tally M x := by simp [tally]

theorem place_tally (s : Side) (A : List (Box d)) (x : Point (d+1)) :
    tally (placeAll s A) x=s.hit x.1*tally A x.2 := by
  induction A with
  | nil => simp [placeAll,tally]
  | cons b A ih =>
    change hit (placeBox s b) x+tally (placeAll s A) x =
      _*(hit b x.2+tally A x.2)
    rw [ih,Nat.mul_add]
    rfl

theorem place_flatten (s : Side) (V : List (List (Box d))) :
    (placeRows s V).flatten=placeAll s V.flatten := by
  induction V with
  | nil => rfl
  | cons C V ih =>
    change (placeAll s C::placeRows s V).flatten=_
    rw [List.flatten_cons,ih,List.flatten_cons]
    simp only [placeAll,List.map_append]

theorem fixed_length (s : Side) (A : List (Box d)) : (placeAll s A).length=A.length :=
  List.length_map (placeBox s)

end Ternary.Leafbirdtail
