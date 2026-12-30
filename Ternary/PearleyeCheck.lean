import Ternary.PearleyeUnique

/-! Width two for the entire connected family. -/
namespace Ternary.Pearleye
open Lower Chart
set_option maxHeartbeats 6180000
set_option maxRecDepth 6186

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

theorem wing_cascade (h : Z.Pairwise Far) : Cascade Z := by
  apply h.imp
  intro e f t
  exact (permits_iff _ _).mp (by simp [permits,t.1])

theorem stars_ordered (r : Nat) (m : Bool) : Cascade (arrange r m) := by
  refine List.pairwise_cons.mpr ⟨?_,wing_cascade (far_wings _ _)⟩
  intro f b
  exact (permits_iff _ _).mp (by simp [permits,(all_rays r m f b).2.1])

theorem tail_width (h : Z.Pairwise Far) (n : Nat) : Width (n+1) Z := by
  induction Z with
  | nil => trivial
  | cons e Z ih =>
    obtain ⟨u,q⟩ := List.pairwise_cons.mp h
    rw [Width]
    refine ⟨?_,ih q⟩
    intro k R a w b
    refine ⟨[Roller.relax (insideForm R e)],by simp,?_⟩
    intro f c y
    rcases List.mem_cons.mp c with rfl|j
    · exact List.mem_cons_self
    obtain ⟨x,z⟩ := y
    have t := (touches_iff e f).mpr ⟨_,(shadow_fixed a w x).mpr b,z⟩
    rw [(u f j).1] at t
    contradiction

theorem two_profiles (r : Nat) (m : Bool) : Width 2 (arrange r m) := by
  rw [Greycap.arrange,Width]
  refine ⟨?_,tail_width (far_wings _ _) 1⟩
  intro k R a w _
  by_cases z : ∃ f∈labels r m, Reaches R w f
  · obtain ⟨f,b,y⟩ := z
    refine ⟨[Roller.relax (insideForm R (root r)),Roller.relax (insideForm R f)],by simp,?_⟩
    intro g c t
    rcases List.mem_cons.mp c with h|h
    · rw [h];exact List.mem_cons_self
    rw [one_wing r m a w g h f b t y]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  refine ⟨[Roller.relax (insideForm R (root r))],by simp,?_⟩
  intro f c y
  rcases List.mem_cons.mp c with h|h
  · rw [h];exact List.mem_cons_self
  exact False.elim (z ⟨_,h,y⟩)

theorem passes (r : Nat) (m : Bool) : Thrushlet.test 2 (arrange r m)=true :=
  (Thrushlet.test_iff _ _).mpr ⟨stars_ordered r m,two_profiles r m⟩

end Ternary.Pearleye
