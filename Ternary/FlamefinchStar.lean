import Ternary.FlamefinchLeaves

/-! Every wing shadow meets the centre in a strict direction. -/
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

def Ray (e f : Sheet d) :=
  touches e f=true ∧ encloses e f=true ∧ sameFree e f=false ∧
    Roller.relax e≠Roller.relax f

theorem ray_step (s : Side) (c : s=lo ∨ s=hi) (h : Ray e f) :
    Ray (placeForm big e) (placeForm s f) := by
  have a : shared (some big) (some s)=true := by rcases c with rfl|rfl <;> rfl
  refine ⟨?_,?_,?_,?_⟩
  · rw [touches]
    change (shared (some big) (some s) && touches e f)=true
    rw [a,h.1];rfl
  · exact h.2.1
  · exact h.2.2.1
  intro z
  exact h.2.2.2 (congrArg (fun x : Sheet (d+1) => x.2) z)

theorem all_rays (r : Nat) (m : Bool) (f) (v : f∈labels r m) : Ray (root r) f := by
  induction r generalizing m with
  | zero =>
    obtain rfl := List.mem_singleton.mp v
    cases m <;> refine ⟨rfl,rfl,rfl,?_⟩ <;> intro h
    · have b : (none : Option Side)=some (.one 0) :=
        congrArg (fun x : Sheet 4 => x.2.2.1) h
      contradiction
    have b : (none : Option Side)=some (.one 0) :=
        congrArg (fun x : Sheet 4 => x.1) h
    contradiction
  | succ r ih =>
    rw [labels] at v
    rcases List.mem_append.mp v with a|a
    · obtain ⟨g,i,rfl⟩ := List.mem_map.mp a
      exact ray_step lo (.inl rfl) (ih false _ i)
    obtain ⟨g,i,rfl⟩ := List.mem_map.mp a
    exact ray_step hi (.inr rfl) (ih true _ i)

end Ternary.Flamefinch
