import Ternary.PeregrinusRequired

/-! Actual intersecting occurrences cannot be separated into different even groups. -/
namespace Ternary.Blueplume
open Lower Chart
set_option maxHeartbeats 6200000
set_option maxRecDepth 6206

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
open Pearleye
open Peregrinus

theorem one_part (V : List (List (Box d))) (m : A∈V) (x : Point d) :
    tally A x≤tally V.flatten x := by
  induction V with
  | nil => contradiction
  | cons C V ih =>
    rw [List.flatten_cons,join_tally]
    rcases List.mem_cons.mp m with rfl|b
    · exact Nat.le_add_right _ _
    exact Nat.le_trans (ih b) (Nat.le_add_left _ _)

theorem two_parts (u : A≠D) (v : A∈V) (t : D∈V) (x : Point d) :
    tally A x+tally D x≤tally V.flatten x := by
  induction V with
  | nil => contradiction
  | cons C V ih =>
    rw [List.flatten_cons,join_tally]
    rcases List.mem_cons.mp v with a|a <;> rcases List.mem_cons.mp t with b|b
    · exact False.elim (u (a.trans b.symm))
    · rw [a]
      exact Nat.add_le_add_left (one_part V b x) _
    · rw [b,Nat.add_comm (tally A x)]
      exact Nat.add_le_add_left (one_part V a x) _
    exact Nat.le_trans (ih a b) (Nat.le_add_left _ _)

theorem partners {c : Box d} (h : Mixed V.flatten M) (s : Solid V)
    (v : A∈V) (t : D∈V) (a : b∈A) (z : c∈D) (u : Meet b c) : A=D := by
  obtain ⟨x,i,j⟩ := u
  have m := tally_mem a i
  have n := tally_mem z j
  have p := all_twice h s v x
  have q := all_twice h s t x
  have f := h x
  apply Classical.byContradiction
  intro y
  have r := two_parts y v t x
  omega

end Ternary.Blueplume
