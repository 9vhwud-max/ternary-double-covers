import Ternary.LeafbirdtailPrepend

/-! The leading side preserves even panels and their tags. -/
namespace Ternary.Leafbirdtail
open Lower Chart
set_option maxHeartbeats 6130000
set_option maxRecDepth 6136

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open Ravenhawk Fairyfly Bandbird Hihi Monarchfly Goldenthroat Pinkwing Silveryeye Russetwing
open Silvercap Blackspur Sharpwing Rockpigeon Paintedwing Rufftail
open scoped Classical
variable {d k j r : Nat} {e f : Sheet d} {A D M : List (Box d)} {V W : List (List (Box d))}
  {Z Y : List (Sheet d)} {w : Window d} {b : Box d} {x : Point d} {mode : Bool}
open Sootywing

theorem place_twice (s : Side) (t : Twice A) : Twice (placeAll s A) := by
  intro x
  have b : s.hit x.1=0 ∨ s.hit x.1=1 := by
    have l (s : Side) (i : Fin 3) : s.hit i=0 ∨ s.hit i=1 := by
      cases s <;> rename_i a <;> revert a i <;> decide
    exact l _ _
  rw [place_tally]
  rcases b with b|b
  · exact .inl (by rw [b,Nat.zero_mul])
  rw [b,Nat.one_mul]
  exact t _

theorem place_fit (s : Side) (t : Starchaser.Fit e A) :
    Starchaser.Fit (placeForm s e) (placeAll s A) := by
  intro b m
  obtain ⟨c,y,rfl⟩ := List.mem_map.mp m
  exact ⟨rfl,t _ y⟩

theorem place_assign (s : Side) (a : Assigned Z V) :
    Assigned (placeLabels s Z) (placeRows s V) := by
  intro C m
  obtain ⟨D,y,rfl⟩ := List.mem_map.mp m
  obtain ⟨f,b,c⟩ := a D y
  exact ⟨_,List.mem_map.mpr ⟨_,b,rfl⟩,place_fit s c⟩

theorem join_assign (h : Assigned Z V) (t : Assigned Y W) :
    Assigned (Z++Y) (V++W) := by
  intro C m
  rcases List.mem_append.mp m with i|i
  · obtain ⟨f,b,c⟩ := h C i
    exact ⟨f,List.mem_append.mpr (.inl b),c⟩
  obtain ⟨f,b,c⟩ := t C i
  exact ⟨f,List.mem_append.mpr (.inr b),c⟩

end Ternary.Leafbirdtail
