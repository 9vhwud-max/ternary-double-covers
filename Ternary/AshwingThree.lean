import Ternary.FeathertailPaths

/-! Every alternative even assignment must use the three terminal forms. -/
namespace Ternary.Ashwing
open Lower Chart
set_option maxHeartbeats 6220000
set_option maxRecDepth 6226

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

theorem paths_in {r : Nat} {m : Bool} (t : 0<r) (j : Bool) :
    Feathertail.path r j∈examples r m := by
  apply List.mem_cons_of_mem
  cases r with
  | zero => contradiction
  | succ r => exact path_mem (r+1) j

theorem three_forms {r : Nat} {m : Bool} {Y : List (Sheet (4+r))} (t : 0<r)
    (h : Retag (examples r m) Y) :
    ∃ e∈Y, ∃ f∈Y, ∃ g∈Y,
      lastForm r e=sideForm false ∧ lastForm r f=centreForm ∧ lastForm r g=sideForm true := by
  have a := preserves_tags (examples_fit _ _) h
  have b := all_nonempty r m
  have c : centre r∈examples r m := List.mem_cons_self
  have l := paths_in (m:=m) t false
  have u := paths_in (m:=m) t true
  obtain ⟨e,i,p⟩ := a _ l (b _ l)
  obtain ⟨f,j,q⟩ := a _ c (b _ c)
  obtain ⟨g,k,v⟩ := a _ u (b _ u)
  exact ⟨e,i,f,j,g,k,path_tail p,central_tail q,path_tail v⟩

theorem fork_tail {r : Nat} (e f g : Sheet (4+r)) :
    forks (lastForm r e) (lastForm r f) (lastForm r g)≤forks e f g := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    rw [lastForm,lastForm,lastForm]
    exact Nat.le_trans (ih e.2 f.2 g.2) (Nat.le_add_left _ _)

end Ternary.Ashwing
