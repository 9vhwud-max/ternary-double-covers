import Ternary.DaggerbillConflict

/-! Even after changing labels the overlap cannot be made coherent. -/
namespace Ternary.Daggerbill
open Lower Chart
set_option maxHeartbeats 6230000
set_option maxRecDepth 6236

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

theorem cannot_align {r} {m : Bool} {e f : Sheet (4+r)}
    (a : Starchaser.Fit e (centre r)) (b : Starchaser.Fit f (Feathertail.path r m)) :
    Conflict e f := by
  induction r with
  | zero =>
    obtain rfl := forced_core a
    obtain rfl := forced_wing (m:=m) b
    cases m <;> exact ⟨rfl,rfl,rfl,rfl⟩
  | succ r ih =>
    rw [centre] at a
    rw [Feathertail.path] at b
    apply extend_conflict (ih (lower_fit a) (lower_fit b))
    have n : centre r≠[] := all_nonempty r m _ List.mem_cons_self
    have y : Feathertail.path r m≠[] :=
      all_nonempty r m _ (List.mem_cons_of_mem _ (path_mem r m))
    exact leading (m:=m) (first_choice a n) (first_choice b y)

theorem retain_conflict {r} {m : Bool} {Y : List (Sheet (4+r))}
    (h : Retag (examples r m) Y) : ∃ e∈Y, ∃ f∈Y, Conflict e f := by
  have a := preserves_tags (examples_fit _ _) h
  have c : centre r∈examples r m := List.mem_cons_self
  have t : Feathertail.path r m∈examples r m :=
    List.mem_cons_of_mem _ (path_mem _ _)
  obtain ⟨e,i,u⟩ := a _ c (all_nonempty r m _ c)
  obtain ⟨f,j,y⟩ := a _ t (all_nonempty r m _ t)
  exact ⟨e,i,f,j,cannot_align u y⟩

theorem no_coherence {r} {m : Bool} {Y : List (Sheet (4+r))}
    (h : Retag (examples r m) Y) : ¬Coherent Y := by
  intro l
  obtain ⟨e,i,f,j,z⟩ := retain_conflict h
  have a := (accepts_iff e f).mpr (l e i f j)
  simp [accepts,z.1,z.2.1] at a

end Ternary.Daggerbill
