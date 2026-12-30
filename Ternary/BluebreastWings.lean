import Ternary.GreenbreastReplace

/-! Two possible wings replicated by a binary guard partition. -/
namespace Ternary.Bluebreast
open Lower Chart
set_option maxHeartbeats 6150000
set_option maxRecDepth 6156

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open Ravenhawk Fairyfly Bandbird Hihi Monarchfly Goldenthroat Pinkwing Silveryeye Russetwing
open Silvercap Blackspur Sharpwing Rockpigeon Paintedwing Rufftail
open scoped Classical
variable {d k j r : Nat} {e f : Sheet d} {A D M : List (Box d)} {V W : List (List (Box d))}
  {Z Y : List (Sheet d)} {w : Window d} {b : Box d} {x : Point d} {mode : Bool}
open Sootywing
open Leafbirdtail
open Greenbreast

def lo : Side := .one 0
def hi : Side := .omitOne 0

def wings : (r : Nat) → Bool → List (List (Box (4+r)))
  | 0, m => [arm m]
  | r+1, _ => placeRows lo (wings r false) ++ placeRows hi (wings r true)

def balance : (r : Nat) → Bool → List (Box (4+r))
  | 0, m => back m
  | r+1, _ => placeAll lo (balance r false) ++ placeAll hi (balance r true)

def labels : (r : Nat) → Bool → List (Sheet (4+r))
  | 0, m => [sideForm m]
  | r+1, _ => placeLabels lo (labels r false) ++ placeLabels hi (labels r true)

theorem wing_labels (r : Nat) (m : Bool) : Assigned (labels r m) (wings r m) := by
  induction r generalizing m with
  | zero =>
    intro C h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨_,List.mem_cons_self,arm_fit m⟩
  | succ r ih => exact join_assign (place_assign lo (ih false)) (place_assign hi (ih true))

theorem wing_twice (r : Nat) (m : Bool) : ∀ C∈wings r m, Twice C := by
  induction r generalizing m with
  | zero =>
    intro C h
    obtain rfl := List.mem_singleton.mp h
    exact arm_twice m
  | succ r ih =>
    intro C h
    rw [wings] at h
    rcases List.mem_append.mp h with a|a
    · obtain ⟨D,y,rfl⟩ := List.mem_map.mp a
      exact place_twice lo (ih false D y)
    obtain ⟨D,y,rfl⟩ := List.mem_map.mp a
    exact place_twice hi (ih true D y)

end Ternary.Bluebreast
