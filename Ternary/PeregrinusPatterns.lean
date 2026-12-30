import Ternary.PearleyeCheck

/-! Every listed singleton profile occurs in the family. -/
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

def Represented (Z : List (Sheet d)) (V : List (List (Box d))) :=
  ∀ f∈Z, ∃ C∈V, Starchaser.Fit f C

theorem wing_represented (r : Nat) (m : Bool) :
    Represented (labels r m) (wings r m) := by
  induction r generalizing m with
  | zero =>
    intro f b
    obtain rfl := List.mem_singleton.mp b
    exact ⟨_,List.mem_cons_self,arm_fit m⟩
  | succ r ih =>
    intro f b
    rw [labels] at b
    rw [wings]
    rcases List.mem_append.mp b with v|v
    · obtain ⟨g,i,rfl⟩ := List.mem_map.mp v
      obtain ⟨C,t,h⟩ := ih false g i
      exact ⟨placeAll lo C,List.mem_append.mpr (.inl (List.mem_map_of_mem t)),place_fit lo h⟩
    obtain ⟨g,i,rfl⟩ := List.mem_map.mp v
    obtain ⟨C,t,h⟩ := ih true g i
    exact ⟨placeAll hi C,List.mem_append.mpr (.inr (List.mem_map_of_mem t)),place_fit hi h⟩

theorem represented (r : Nat) (m : Bool) :
    Represented (Greycap.arrange r m) (examples r m) := by
  intro f b
  rcases List.mem_cons.mp b with h|h
  · rw [h]
    exact ⟨_,List.mem_cons_self,root_fit r⟩
  obtain ⟨C,t,a⟩ := wing_represented r m f h
  exact ⟨C,List.mem_cons_of_mem _ t,a⟩

theorem nodup_patterns (r : Nat) (m : Bool) :
    ((Greycap.arrange r m).map Roller.relax).Nodup := by
  apply List.pairwise_map.mpr
  refine List.pairwise_cons.mpr ⟨?_,(far_wings r m).imp (fun h => h.2)⟩
  intro f b
  exact (all_rays r m f b).2.2.2

end Ternary.Peregrinus
