import Ternary.PeregrinusPatterns

/-! A lower bound even for per-occurrence relabelling. -/
namespace Ternary.Peregrinus
open Lower Chart
set_option maxHeartbeats 6190000
set_option maxRecDepth 6196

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

/-- The competing label list need only explain each occurrence separately. -/
def Names (Y : List (Sheet d)) (L : List (Box d)) :=
  ∀ b∈L, ∃ f∈Y, Matches f b

theorem explained (a : Roller.Tags Y V) : Names Y V.flatten := by
  intro b v
  obtain ⟨C,h,c⟩ := List.mem_flatten.mp v
  obtain ⟨f,t,u⟩ := a C h (by intro j;rw [j] at c;exact List.not_mem_nil c)
  exact ⟨f,t,u b c⟩

theorem inject_patterns (a : Represented Z V) (u : ∀ C∈V, C≠[])
    (b : Names Y V.flatten) : Z.map Roller.relax ⊆ Y.map Roller.relax := by
  intro t y
  obtain ⟨f,i,rfl⟩ := List.mem_map.mp y
  obtain ⟨C,h,g⟩ := a f i
  obtain ⟨v,l⟩ := List.exists_mem_of_ne_nil C (u C h)
  obtain ⟨e,j,z⟩ := b v (List.mem_flatten.mpr ⟨C,h,l⟩)
  have q := Roller.unique_pattern (Roller.plain_relax f) (Roller.relaxed (g v l))
  have p := Roller.unique_pattern (Roller.plain_relax e) (Roller.relaxed z)
  exact List.mem_map.mpr ⟨e,j,p.trans q.symm⟩

theorem requires_many {r : Nat} {m : Bool} {Y : List (Sheet (4+r))}
    (b : Names Y (examples r m).flatten) : 2^r+1≤Y.length := by
  have h := (nodup_patterns r m).length_le_of_subset
    (inject_patterns (represented r m) (all_nonempty r m) b)
  rwa [List.length_map,List.length_map,(account r m).2.1] at h

end Ternary.Peregrinus
