import Ternary.BarbtailOrder

/-! The minimum possible local width remains exactly two. -/
namespace Ternary.Barbtail
open Lower Chart
set_option maxHeartbeats 6240000
set_option maxRecDepth 6246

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
open Blueplume
open Feathertail
open Forestking
open Ashwing
open Daggerbill

theorem two_needed (b : Conflict e f) (l : e∈Z) (j : f∈Z) (a : Cascade Z) :
    ¬Width 1 Z := by
  induction Z with
  | nil => contradiction
  | cons g Z ih =>
    rcases List.mem_cons.mp l with rfl|u
    · exact first_distinct b j
    rcases List.mem_cons.mp j with rfl|y
    · exact False.elim (other_first b u a)
    intro h
    rw [Width] at h
    exact ih u y (List.pairwise_cons.mp a).2 h.2

theorem reject_one {r} {m : Bool} {Y : List (Sheet (4+r))}
    (h : Retag (examples r m) Y) : Thrushlet.test 1 Y=false := by
  obtain ⟨e,i,f,j,b⟩ := retain_conflict h
  cases t : Thrushlet.test 1 Y with
  | false => rfl
  | true =>
    obtain ⟨a,u⟩ := (Thrushlet.test_iff _ _).mp t
    exact False.elim (two_needed b i j a u)

theorem exact_width (r : Nat) (m : Bool) :
    Thrushlet.test 2 (Greycap.arrange r m)=true ∧
    Thrushlet.test 1 (Greycap.arrange r m)=false := by
  refine ⟨passes r m,reject_one (r:=r) (m:=m) ?_⟩
  refine ⟨examples r m,payment r m,fun _ h => h,exact_family r m,groups_even r m,?_⟩
  exact fun C h _ => examples_fit r m C h

end Ternary.Barbtail
