import Ternary.BluebreastBalance

/-! The actual mixed cover, not merely its list of templates. -/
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

def examples (r : Nat) (m : Bool) := centre r::wings r m
def payment (r : Nat) (m : Bool) := remainingMasks r ++ balance r m
def arrange (r : Nat) (m : Bool) := root r::labels r m

theorem exact_family (r : Nat) (m : Bool) :
    Mixed (examples r m).flatten (payment r m) := by
  intro x
  rw [examples,List.flatten_cons,payment,join_tally,join_tally]
  have v := central_swap r x
  have := wing_total r m x
  omega

theorem groups_even (r : Nat) (m : Bool) : Solid (examples r m) := by
  intro C h
  apply even
  rcases List.mem_cons.mp h with rfl|t
  · exact centre_twice r
  exact wing_twice r m _ t

theorem examples_fit (r : Nat) (m : Bool) : Assigned (arrange r m) (examples r m) := by
  intro C h
  rcases List.mem_cons.mp h with rfl|t
  · exact ⟨_,List.mem_cons_self,root_fit _⟩
  obtain ⟨e,b,c⟩ := wing_labels r m C t
  exact ⟨e,List.mem_cons_of_mem _ b,c⟩

theorem wing_order (r : Nat) (m : Bool) (C) (t : C∈wings r m) : C.length=4 := by
  induction r generalizing m with
  | zero =>
    obtain rfl := List.mem_singleton.mp t
    cases m <;> rfl
  | succ r ih =>
    rw [wings] at t
    rcases List.mem_append.mp t with a|a
    · obtain ⟨D,y,rfl⟩ := List.mem_map.mp a
      rw [fixed_length,ih false D y]
    obtain ⟨D,y,rfl⟩ := List.mem_map.mp a
    rw [fixed_length,ih true D y]

end Ternary.Greycap
