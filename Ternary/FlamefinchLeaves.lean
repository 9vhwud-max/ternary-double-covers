import Ternary.GreycapEquality

/-! Pairwise disjoint wing shadows with different singleton profiles. -/
namespace Ternary.Flamefinch
open Lower Chart
set_option maxHeartbeats 6170000
set_option maxRecDepth 6176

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

def Far (e f : Sheet d) := touches e f=false ∧ Roller.relax e≠Roller.relax f

theorem far_same (s : Side) (a : Far e f) : Far (placeForm s e) (placeForm s f) := by
  constructor
  · rw [touches]
    change (shared (some s) (some s) && touches e f) = false
    rw [a.1,Bool.and_false]
  intro h
  exact a.2 (congrArg (fun x : Sheet (d+1) => x.2) h)

theorem far_across (e f : Sheet d) : Far (placeForm lo e) (placeForm hi f) := by
  refine ⟨rfl,?_⟩
  intro h
  have t : (some (.one 0) : Option Side)=none :=
    congrArg (fun x : Sheet (d+1) => x.1) h
  contradiction

theorem far_wings (r : Nat) (m : Bool) : (labels r m).Pairwise Far := by
  induction r generalizing m with
  | zero => exact List.pairwise_cons.mpr ⟨by simp,List.Pairwise.nil⟩
  | succ r ih =>
    rw [labels,List.pairwise_append,placeLabels,placeLabels,List.pairwise_map,List.pairwise_map]
    refine ⟨(ih false).imp (fun t => far_same _ t),(ih true).imp (fun t => far_same _ t),?_⟩
    intro e p f q
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp p
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp q
    exact far_across a b

end Ternary.Flamefinch
