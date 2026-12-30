import Ternary.FlamefinchStar

/-! Only a single leaf can be reached by a given central face. -/
namespace Ternary.Pearleye
open Lower Chart
set_option maxHeartbeats 6180000
set_option maxRecDepth 6186

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open Ravenhawk Fairyfly Bandbird Hihi Monarchfly Goldenthroat Pinkwing Silveryeye Russetwing
open Silvercap Blackspur Sharpwing Rockpigeon Paintedwing Rufftail
open scoped Classical
variable {d k j r : Nat} {e f : Sheet d} {A D M : List (Box d)} {V W : List (List (Box d))}
  {Z Y : List (Sheet d)} {w : Window d} {b : Box d} {x : Point d} {mode : Bool}
open Sootywing
open Leafbirdtail
open Greenbreast
open Bluebreast
open Greycap
open Thrushlet
open Flamefinch

theorem exclusive (v : Cut) :
    allows (some lo) v=true → allows (some hi) v=true → False := by
  cases v with
  | none => decide
  | some i => revert i;decide

theorem one_wing (r : Nat) (m : Bool) {R : Frame (4+r) k} (a : Shape R (root r))
    (w : Window (4+r)) (f) (b : f∈labels r m) (g) (c : g∈labels r m)
    (y : Reaches R w f) (z : Reaches R w g) : f=g := by
  induction r generalizing m k with
  | zero =>
    rw [List.mem_singleton.mp b,List.mem_singleton.mp c]
  | succ r ih =>
    cases R with
    | pass R => exact False.elim (by have t := a.1; cases t)
    | lock R =>
      obtain ⟨v,w⟩ := w
      rw [labels] at b c
      obtain ⟨p,l⟩ := (locked_reach _ _ _ f).mp y
      obtain ⟨q,u⟩ := (locked_reach _ _ _ g).mp z
      rcases List.mem_append.mp b with b|b <;>
        rcases List.mem_append.mp c with c|c <;>
        obtain ⟨f,bf,rfl⟩ := List.mem_map.mp b <;>
        obtain ⟨g,cg,rfl⟩ := List.mem_map.mp c
      · exact congrArg (placeForm lo) (ih false a.2 w f bf g cg l u)
      · exact False.elim (exclusive v p q)
      · exact False.elim (exclusive v q p)
      exact congrArg (placeForm hi) (ih true a.2 w f bf g cg l u)

end Ternary.Pearleye
