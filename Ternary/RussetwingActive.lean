import Ternary.SilveryeyeSufficient

/-! Transfer by retaining every projected occurrence. -/
namespace Ternary.Russetwing
open Lower Chart
set_option maxHeartbeats 5510000
set_option maxRecDepth 5516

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
open Silveryeye

variable {r : Frame d k}

theorem first_on (p : Shape r e) (a : Shadow e w)
    (h : Prescribed e A) (x : Window k) :
    flag A (plug r w x)=flag (A.map (trim r)) x := by
  cases A with
  | nil => rfl
  | cons b A =>
    change mark (plug r w x) b=mark x (trim r b)
    rw [keep_mark]
    simp [kept,common_factor p (h b List.mem_cons_self),active_one a]

theorem first_off (h : Prescribed e A) (a : ¬Shadow e w) : flag A w=0 := by
  cases A with
  | nil => rfl
  | cons b A => exact mark_off (h b List.mem_cons_self) a

def Suitable (e : Sheet d) (A : List (Box d)) :=
  Prescribed e A ∧ ∀ {k} {r : Frame d k}, Shape r e → Ready (A.map (trim r))

theorem obeys_of_match (h : Matches e b) : Obeys e b := by
  induction d with
  | zero => trivial
  | succ d ih =>
    exact ⟨fun s a => by simpa [a] using h.1, ih h.2⟩

theorem suitable_of_fit (h : Starchaser.Fit e A) : Suitable e A := by
  refine ⟨fun b m => obeys_of_match (h b m),?_⟩
  intro k r p
  apply stair_ready
  intro b m
  obtain ⟨c,t,rfl⟩ := List.mem_map.mp m
  exact pure_stair (trim_pair p (h c t))

theorem active (p : Shape r e) (a : Shadow e w)
    (h : Prescribed e A) (g : Even A) (y : Ready (A.map (trim r))) :
    Transfer r w A := by
  refine ⟨A.map (trim r),⟨even_trim p h g,y⟩,fun x =>
    ⟨bit_on p h a x,?_,first_on p a h x⟩⟩
  rw [cut_marks,all_kept p h a]

end Ternary.Russetwing
