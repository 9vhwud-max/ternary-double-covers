import Ternary.AshwingThree

/-! No choice of labels and common suffix order can replace the local argument. -/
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

def Obstruction (Y : List (Sheet d)) :=
  ∃ e∈Y, ∃ f∈Y, ∃ g∈Y, ∀ x y z : Sheet d,
    (columns e f g).Perm (columns x y z) →
    ¬(Agree false x false y ∧ Agree false z false y)

theorem robust {r : Nat} {m : Bool} {Y : List (Sheet (4+r))} (t : 0<r)
    (h : Retag (examples r m) Y) : Obstruction Y := by
  obtain ⟨e,i,f,j,g,k,a,b,c⟩ := three_forms t h
  have l := fork_tail e f g
  have u := fork_tail g f e
  rw [a,b,c] at l u
  refine ⟨e,i,f,j,g,k,fun _ _ _ q => ?_⟩
  exact no_order e f g (Nat.le_trans (by decide) l) (Nat.le_trans (by decide) u) q

theorem sharp_connected (r : Nat) (m : Bool) (t : 0<r) :
    Mixed (examples r m).flatten (payment r m) ∧
    Solid (examples r m) ∧
    Assigned (Greycap.arrange r m) (examples r m) ∧
    Thrushlet.test 2 (Greycap.arrange r m)=true ∧
    Greylag.groups (examples r m)=2^r+1 ∧
    (examples r m).flatten.length+(payment r m).length=2^(4+r)+(2^r+1) ∧
    (∀ Y, Retag (examples r m) Y → 2^r+1≤Y.length ∧ Obstruction Y) := by
  refine ⟨exact_family r m,groups_even r m,examples_fit r m,passes r m,(account r m).1,
    ?_,fun Y h => ⟨lower_retag h,robust t h⟩⟩
  rw [attains,(account r m).1]

end Ternary.Ashwing
