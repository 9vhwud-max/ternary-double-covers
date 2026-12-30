import Ternary.PinkwingBudget

/-! Transporting the signal, mark count and extra demand together. -/
namespace Ternary.Silveryeye
open Lower Chart
set_option maxHeartbeats 5500000
set_option maxRecDepth 5506

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d k : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Ravenhawk
open Fairyfly
open Bandbird
open Hihi
open Monarchfly
open Goldenthroat
open Pinkwing

variable {r : Frame d k}

/-- Transfer the signal, mark payment and the extra demand together. -/
def Transfer (r : Frame d k) (w : Window d) (A : List (Box d)) : Prop :=
  ∃ B : List (Box k), Sound B ∧ ∀ x,
    bit A (plug r w x)=bit B x ∧
    charge A (plug r w x)=charge B x ∧ flag A (plug r w x)=flag B x

theorem lift_groups (V : List (List (Box d))) (M : List (Box d))
    (h : ∀ C∈V, Transfer r w C) :
    ∃ U : List (List (Box k)), regular U ∧ ∀ x,
      points V M (plug r w x)=points U (cutList r w M) x ∧
      funds V M (plug r w x)=funds U (cutList r w M) x ∧
      demand V (plug r w x)=demand U x := by
  induction V with
  | nil =>
    refine ⟨[],by simp [regular],fun x => ?_⟩
    have a := cut_marks r w M x
    exact ⟨congrArg (0+·) a,congrArg (0+·) a,rfl⟩
  | cons C V ih =>
    obtain ⟨D,p,t⟩ := h C List.mem_cons_self
    obtain ⟨U,q,j⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    refine ⟨D::U,?_,fun x => ?_⟩
    · intro L l
      rcases List.mem_cons.mp l with rfl|a
      · exact p
      exact q L a
    obtain ⟨i,u,v⟩ := j x
    obtain ⟨a,b,c⟩ := t x
    unfold points at i
    unfold funds at u
    unfold demand at v
    simp only [points,funds,demand,total_cons,a,b,c]
    omega

end Ternary.Silveryeye
