import Ternary.GreycapFamily

/-! Every nonempty group contributes exactly one to the surplus. -/
namespace Ternary.Greycap
open Lower Chart
set_option maxHeartbeats 6160000
set_option maxRecDepth 6166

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

theorem all_nonempty (r : Nat) (m : Bool) (C) (h : C∈examples r m) : C≠[] := by
  rcases List.mem_cons.mp h with rfl|t
  · have a := (central_counts r).1
    intro b
    rw [b] at a
    contradiction
  have a := wing_order r m C t
  intro b
  rw [b] at a
  contradiction

theorem live_total (t : ∀ C∈V, C≠[]) : Greylag.groups V=V.length := by
  induction V with
  | nil => rfl
  | cons C V ih =>
    have h := ih (fun D y => t D (List.mem_cons_of_mem _ y))
    have a : Greylag.live C=1 := by simp [Greylag.live,t _ List.mem_cons_self]
    change Greylag.live C+Greylag.groups V=V.length+1
    omega

theorem account (r : Nat) (m : Bool) :
    Greylag.groups (examples r m)=2^r+1 ∧
    (arrange r m).length=2^r+1 ∧ (examples r m).flatten.length=6+4*2^r ∧
    (payment r m).length+5=13*2^r := by
  rw [live_total (all_nonempty r m)]
  have a := central_counts r
  have b := wing_counts r m
  simp only [examples,arrange,payment,List.length_cons,List.flatten_cons,List.length_append]
  omega

theorem attains (r : Nat) (m : Bool) :
    (examples r m).flatten.length+(payment r m).length =
      2^(4+r)+Greylag.groups (examples r m) := by
  have := account r m
  rw [Nat.pow_add,show 2^4=16 by rfl]
  omega

end Ternary.Greycap
