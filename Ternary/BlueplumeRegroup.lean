import Ternary.BlueplumeTogether

/-! A label obstruction surviving arbitrary even regrouping. -/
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

/-- Even the masks in a competing cover are allowed to change.
    Only inclusion of the original ordinary box types is required. -/
def Retag (V : List (List (Box d))) (Y : List (Sheet d)) :=
  ∃ (W : List (List (Box d))) (M : List (Box d)),
    V.flatten ⊆ W.flatten ∧ Mixed W.flatten M ∧ Solid W ∧ Roller.Tags Y W

theorem container (h : Mixed W.flatten M) (s : Solid W) (t : A⊆W.flatten)
    (v : AllMeet A) (a : A≠[]) :
    ∃ D∈W, D≠[] ∧ A⊆D := by
  obtain ⟨b,l⟩ := List.exists_mem_of_ne_nil A a
  obtain ⟨D,y,z⟩ := List.mem_flatten.mp (t l)
  refine ⟨D,y,by intro u;rw [u] at z;exact List.not_mem_nil z,?_⟩
  intro c p
  obtain ⟨F,i,j⟩ := List.mem_flatten.mp (t p)
  rw [partners h s y i z j (v b l c p)]
  exact j

theorem preserves_tags (a : Assigned Z V) (b : Retag V Y) : Roller.Tags Y V := by
  obtain ⟨W,M,u,h,s,g⟩ := b
  intro C y z
  obtain ⟨e,_,q⟩ := a C y
  have i : C⊆W.flatten := fun _ m => u (List.mem_flatten.mpr ⟨_,y,m⟩)
  have v : AllMeet C := fun _ l _ t => meet_template (q _ l) (q _ t)
  obtain ⟨D,f,t,p⟩ := container h s i v z
  obtain ⟨e,k,j⟩ := g D f t
  exact ⟨e,k,fun _ l => j _ (p l)⟩

theorem lower_retag {r : Nat} {m : Bool} {Y : List (Sheet (4+r))}
    (h : Retag (examples r m) Y) : 2^r+1≤Y.length :=
  requires_many (explained (preserves_tags (examples_fit _ _) h))

end Ternary.Blueplume
